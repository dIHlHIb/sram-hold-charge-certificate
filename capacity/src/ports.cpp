// Check the common 64-row cell invariant and export outward port intervals.
#include "column.hpp"

struct Contract {
    ofstream out;
    explicit Contract(const char *p):out(p){
        out<<"quantity,unit,lower_nano,upper_nano\n";
    }
    void add(const string& name,const string& unit,B v) {
        B scale=v*1000000000;
        require(scale.mag()<1e14,"export overflow");
        out<<name<<","<<unit<<","<<int64_t(floor(scale.lo))<<","<<int64_t(ceil(scale.hi))<<"\n";
    }
    void finish(){out.close();require(out.good(),"port file");}
};

// Conductive drain current minus a times low flow minus b times high flow.
// The channel drops out of id+is before interval evaluation.
struct Sample {
    B id, residual, fh;
    B eval(B a,B b)const{return (1-a)*id+a*residual-b*fh;}
};
struct Plane {
    double u,v,w;
    double value(double a,double b)const{return (1-a)*u+a*v-b*w;}
};
struct Envelope {
    vector<Sample> rows;
    void solve(Contract& out,string name,bool lower) {
        require(!rows.empty(),"empty support");
        // Optimize a finite max of affine costs by adding violated cuts.
        // Only the final exhaustive interval sweep contributes evidence.
        vector<Plane> x,cuts;
        for(auto& s:rows){
            if(lower)x.push_back({-s.id.lo,-s.residual.lo,-s.fh.hi});
            else x.push_back({s.id.hi,s.residual.hi,s.fh.lo});
        }
        int ai=500,bi=0;
        for(int it=0;it<30;it++){
            double a=ai*.001,b=bi*.001;
            Plane worst=x.front();
            for(auto p:x)if(p.value(a,b)>worst.value(a,b))worst=p;
            cuts.push_back(worst);
            double score=1e5;
            for(int i=300;i<=700;i+=2)for(int j=0;j<=240;j+=2){
                double z=-1e5;
                for(auto p:cuts)z=max(z,p.value(i*.001,j*.001));
                if(z<score){score=z;ai=i;bi=j;}
            }
            if(score>=worst.value(a,b)-1e-12)break;
        }
        require(ai>=0&&ai<=1000&&bi>=0,"coefficient signs");
        B a=mv(ai),b=mv(bi);
        B j=rows.front().eval(a,b);
        for(auto& s:rows)j=hull(j,s.eval(a,b));
        printf("%s records %zu a=%d/1000 b=%d/1000 J [%.1074g,%.1074g] mA\n",
               name.c_str(),rows.size(),ai,bi,j.lo,j.hi);
        out.add(name+"_a","per1000",ai);
        out.add(name+"_b","per1000",bi);
        out.add(name,"mA",j);
    }
};

// Use −30 mV on the n and p gates whose drains are at H, +30 mV on the n
// and p gates whose drains are at L, and +30 mV on both access gates.
// Both access gates see 1.030 V at full drive.
Port fixedAccess(B s){
    Accum all;
    for(int d=700;d<1100;d+=20)
        all.push(accessBox({span(d,d+20),mv(1030),extend(s)}));
    return all.get();
}
Two fastInverters(Core& c, State& t){
    Two f{0,0};
    for(int i:{0,1})for(int pol:{0,1}){
        B d=c.norm(pol,c.phys(i,t.v[i]));
        B g=c.norm(pol,c.phys(1-i,t.v[1-i])+mv(i?30:-30));
        Entry v=c.split(pol,{extend(d),extend(g),0},false);
        require(v.ok,"fixed inverters");
        int dir=(pol?-1:1)*sign(i);
        f[i]=f[i]-dir*v.t[0].f;
        f[1-i]=f[1-i]+dir*v.t[1].f;
    }
    return f;
}

void extract(Contract& out,Atlas& off,Atlas& on,const Levels& start,
             Two selected,Two rest,Two rec){
    Core& c=on.cell.c;
    for(int i:{0,1}){
        string side=i?"L":"H";
        out.add("selected_"+side,"V",selected[i]);
        out.add("ready_"+side,"V",rest[i]);
        out.add("recovery_"+side,"V",rec[i]);
        for(bool recovery:{false,true}){
            auto x=recovery?rec[i]:rest[i];
            auto p=off.idleBounds(i,x);
            string key=(recovery?"rec_":"idle_")+side+"_";
            out.add(key+"I","mA",p.id);
            out.add(key+"dd","fF",p.dd);
            out.add(key+"ds","fF",p.ds);
        }
        auto p=accessRange(c.phys(i,rest[i]),997,1003,-30,30);
        out.add("launch_Q"+side,"fC",p.qd);
        // The first four faces are the signed coordinate vectors.
        out.add("z"+side,"fC",B(-start[i+2],start[i])+sym(budget.hi));
    }
    vector<Port> fast[2];
    vector<vector<Port>> below;
    Accum at990,above930[2];
    for(int i:{0,1})for(B x:c.xs[i]){
        B s=c.phys(i,x);
        fast[i].push_back(fixedAccess(s));
        if(i==1){
            vector<Port> layer;
            for(auto [g,h]:on.cell.gates)layer.push_back(accessRange(s,700,850,g,h));
            below.push_back(std::move(layer));
        }
        if(x.lo<=selected[i].hi&&x.hi>=selected[i].lo){
            if(!i)at990.push(accessRange(s,990,990,-30,1030));
            above930[i].push(accessRange(s,930,1100,950,1030));
        }
    }
    out.add("at990_QH","fC",at990.get().qd);
    for(int i:{0,1})out.add(i?"above930_QL":"above930_QH","fC",above930[i].get().qd);
    Accum all[2],plateau[2],near;
    Envelope upper,lower,corner;
    Atlas full(off.cell);
    full.tiles.clear();
    vector<B> inverterL;
    for(auto r:on.kept(start)){
        auto& t=*r->t;
        int ih=t.index[0],il=t.index[1];
        auto& h=on.cell.ports[0][ih];
        auto& l=on.cell.ports[1][il];
        auto& q=below[il].at(r->l-l.data());
        all[0].push(*r->h);all[1].push(*r->l);near.push(q);
        upper.rows.push_back({q.id,q.net-t.f[1],r->f[0]});
        if(r->plateau){
            plateau[0].push(*r->h);plateau[1].push(*r->l);
            lower.rows.push_back({r->l->id,r->l->net-t.f[1],r->f[0]});
        }
        if(r->l==&l.back()&&r->h==&h.back()){
            Two f=fastInverters(c,t);
            auto& fl=fast[1][il];
            auto& fh=fast[0][ih];
            corner.rows.push_back({fl.id,fl.net-f[1],f[0]+fh.is});
            full.tiles.push_back({&t,&fh,&fl,
                {t.z[0]-(fh.qs-on.cell.ref[0].qs),t.z[1]+(fl.qs-on.cell.ref[1].qs)},
                {f[0]+fh.is,f[1]-fl.is},true});
            inverterL.push_back(f[1]);
        }
    }
    for(int i:{0,1}){
        string side=i?"L":"H";
        out.add("I"+side,"mA",all[i].get().id);
        out.add("Q"+side,"fC",all[i].get().qd);
        out.add("plateau_Q"+side,"fC",plateau[i].get().qd);
        out.add("plateau_I"+side,"mA",plateau[i].get().id);
    }
    out.add("below850_IL","mA",near.get().id);
    upper.solve(out,"load",false);
    lower.solve(out,"signal",true);
    corner.solve(out,"initial_fast",true);
    Levels k=start;
    for(int i=0;i<16;i++){
        auto next=full.focus(k);
        full.audit(k,next,"fast "+to_string(i));
        k=next;
    }
    full.audit(k,k,"sustained");
    Envelope sustained;
    for(auto r:full.kept(k)){
        B f=inverterL.at(r-full.tiles.data());
        sustained.rows.push_back({r->l->id,r->l->net-f,r->f[0]});
    }
    sustained.solve(out,"fast",true);
    out.finish();
}

int main(int argc,char**argv)try{
    require(argc==3,"usage: ports levels.csv ports.csv");
    volatile double tiny_test=numeric_limits<double>::min();
    require(fegetround()==FE_TONEAREST&&tiny_test*.5>0,"arithmetic environment");
    Core c(5);
    Cell idle(c,false),active(c,true);
    faces={{1,0},{0,1},{-1,0},{0,-1}};
    for(int j=1;j<8;j++)for(int a:{1,-1})for(int b:{1,-1})
        faces.push_back({a*j/8.,b*(8-j)/8.});
    auto layers=replay(argv[1]);
    Atlas off(idle),on(active,layers.front());
    auto& a=layers.front();
    auto& k=layers.back();
    start(idle,k);
    Two selected=on.audit(a,a,"selected");
    Two rec{};
    for(int i=0;i<16;i++){
        auto u=off.audit(layers[i],layers[i+1],"idle "+to_string(i));
        for(int j:{0,1})rec[j]=hull(rec[j],u[j]);
    }
    auto rest=off.audit(k,k,"ready");
    for(auto u:{selected,rec,rest})for(auto x:u)within(x,-.35,.35,"storage bound");
    Contract port(argv[2]);
    extract(port,off,on,a,selected,rest,rec);
    stats("ports complete");
    puts("PASS local checks");
    return 0;
}catch(exception& e){printf("REFUSED %s\n",e.what());return 1;}
