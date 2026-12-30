// Bounds for the unanimous far group. Use capacity's scalar law, interval
// elementary functions, signed charge convention and full-domain audit.
#define main reference_main
#include "ports.cpp"
#undef main
using Vec=Two;
struct Inv {Vec q{},f{};};
Law law(1000,30);
Inv inverter(Vec v){
    Inv o;
    for(int i:{0,1}){
        o.q[i]=o.q[i]+dec(.2)*v[i];
        for(int p:{0,1}){
            B d=law.norm(p,law.phys(i,v[i]));
            B g=law.norm(p,law.phys(1-i,v[1-i])+mv(i?30:-30));
            auto E=law.split(p,{extend(d),extend(g),0},false);
            require(E.ok,"inverter");
            for(int j:{0,1}){
                int a=i^j, dir=sign(a)*(p?-1:1);
                o.q[a]=o.q[a]+dir*E.t[j].q;
                o.f[a]=o.f[a]-dir*E.t[j].f;
            }
        }
    }
    return o;
}
B coefA=mv(500),coefB=mv(120),slope=mv(164);
struct Bank {
    B qs,is,drain,combo,raw;
    Bank(int i, B v){
        B src=extend(law.phys(i,v));
        bool first=true;
        for(int d=700;d<1100;){
            int next=d+(i?2:10);
            auto b=span(d,next);
            auto p=accessBox({b,mv(1030),src});
            auto save=[&](B& dest,B y){dest=first?y:hull(dest,y);};
            save(qs,sign(i)*p.qs); save(is,-sign(i)*p.is);
            save(drain,p.qd-dec(.7977)*b);
            save(combo,(1-coefA)*p.id+coefA*p.net-slope*(b-mv(700)));
            save(raw,p.id);
            first=false;d=next;
        }
    }
};
struct Tile{Vec v,z,f;B j,drain,I;};
struct Direction{
    double h,l;
    B operator()(Vec v) const {return h*v[0]+l*v[1];}
};
vector<Direction> planes;
vector<Tile> tiles;
using Walls=vector<double>;
bool use(const Tile& t,const Walls& w){
    for(size_t i=0;i<w.size();i++)if(planes[i](t.z).lo>w[i])return false;
    return true;
}
void makeGrid(){
    const auto ref=inverter({B(0),B(0)}).q;
    Vec zero;
    for(int i:{0,1})zero[i]=ref[i]+sign(i)*accessBox({1,0,1-i}).qs;
    vector<B> vs[2];
    vector<Bank> banks[2];
    for(int i:{0,1}){
        int end=i?321:236;
        for(int n=i?-96:-166;n<end;){
            int k=(i?n>=158&&n<250:n>=-50&&n<40)?1:4;
            if(i?n<158:n< -50)k=2;
            int m=(i && n>=180 && n<240) ? 4:1;
            for(int r=0;r<m;r++){
                vs[i].push_back(span(m*n+k*r,m*n+k*(r+1))/m);
                banks[i].emplace_back(i,vs[i].back());
            }
            n+=k;
        }
    }
    for(int x=0;x<int(vs[0].size());x++)for(int y=0;y<int(vs[1].size());y++){
        Vec v{vs[0][x],vs[1][y]};
        auto &h=banks[0][x],&l=banks[1][y];
        auto a=inverter(v);
        Vec z{a.q[0]+h.qs-zero[0],a.q[1]+l.qs-zero[1]};
        Vec f{a.f[0]+h.is-mv(5),a.f[1]+l.is-mv(5)};
        B j=l.combo-coefA*(a.f[1]-mv(5))-coefB*f[0];
        tiles.push_back({v,z,f,j,l.drain+coefA*z[1]+coefB*z[0],l.raw});
    }
    stats("fixed grid");
}
Walls initial(){
    faces={{1,0},{0,1},{-1,0},{0,-1}};
    for(int j=1;j<8;j++)for(int a:{1,-1})for(int b:{1,-1})
        faces.push_back({a*j/8.,b*(8-j)/8.});
    auto levels=replay("levels.csv").front();
    for(size_t i=0;i<faces.size();i++){
        planes.push_back({faces[i].x,faces[i].y});
        levels[i]=(B(levels[i])+faces[i].allowance()).hi;
    }
    return levels;
}
Walls original;
ofstream contacts, bounds;
struct Limit{int step; double alpha,upper,lower;};
// Per-cell current after subtracting .164*(b1-.70), five-cell drain residual.
const Limit levels[]={
    {0,.656,2.60,-2.84}, {2,.684,2.16,-1.90},
    {4,.693,1.90,-1.35}, {6,.702,1.68,-.95},
    {8,.704,1.56,-.68}, {10,.706,1.45,-.49},
    {11,.7074,1.41,-.40}, {16,.7091,1.29,-.14},
    {22,.710,1.21,0}, {32,.7105,1.15,.09}
};
Walls contract(int step,Walls w){
    vector<Tile*> kept;
    auto add=[](B& a,B v,bool first){a=first?v:hull(a,v);};
    Vec v,z;B floor,drain,I;
    for(auto& t:tiles)if(use(t,w)){
        bool first=kept.empty();
        for(int i:{0,1}){
            add(v[i],t.v[i],first);add(z[i],t.z[i],first);
        }
        add(floor,t.j,first);add(drain,t.drain,first);add(I,t.I,first);
        kept.push_back(&t);
    }
    require(!kept.empty(),"empty");
    printf("%2d %5zu x %6.3f %6.3f l %6.3f %6.3f zH %6.3f %6.3f zL %6.3f %6.3f J %9.6f %9.6f e %7.4f %7.4f I %.4f %.4f\n",step,kept.size(),v[0].lo,v[0].hi,v[1].lo,v[1].hi,z[0].lo,z[0].hi,z[1].lo,z[1].hi,floor.lo,floor.hi,drain.lo,drain.hi,I.lo,I.hi);
    for(auto bound:levels)if(step>=bound.step){
        within(floor,bound.alpha,.728,"effective draw");
        within(5*drain,bound.lower,bound.upper,"five residual");
    }
    bounds << step << " " << floor.lo << " " << floor.hi << " "
           << (5*drain).lo << " " << (5*drain).hi << "\n";
    auto u=w;
    // Each inward shift must pass a new exhaustive contact check.
    for(size_t i=0;i<w.size();i++){
        auto p=planes[i];
        double a=w[i];
        if(step<32)for(double v:{1.,.7,.5,.35,.25,.18,.13,.09,.065,.045,.033,.022,.016,.011,.008,.006,.004,.003,.002,.001,.0005,.00025,.0001}){
            double b=down(w[i]-.5*v)+.000001;
            for(auto t:kept)if(p(t->f).hi>=-v)b=max(b,up(p(t->z).hi));
            u[i]=min(u[i],b);
        }
        require(u[i]<=a && a<=original[i],"nested");
        int count=0;
        double rate=-1000, excluded=-1000;
        for(auto t:kept){
            double top=p(t->z).hi;
            if(top<u[i]){excluded=max(excluded,top);continue;}
            ++count;
            rate=max(rate,p(t->f).hi);
        }
        if(u[i]<original[i])require((B(rate)+2*(B(a)-u[i])).hi<0,"contact");
        contacts << step << " " << i << " " << kept.size() << " " << count
                 << " " << a << " " << u[i] << " " << rate << " " << excluded << "\n";
    }
    return u;
}
// Recompute the original launch, storage, inversion and current checks.
void base(){
    Core c(5);
    Cell idle(c,false),active(c,true);
    auto levels=replay("levels.csv");
    Atlas off(idle),on(active,levels.front());
    auto& a=levels.front(); auto& k=levels.back();
    start(idle,k);
    auto selected=on.audit(a,a,"selected");
    Two rec{};
    for(int i=0;i<16;i++){
        auto u=off.audit(levels[i],levels[i+1],"idle "+to_string(i));
        for(int j:{0,1})rec[j]=hull(rec[j],u[j]);
    }
    auto rest=off.audit(k,k,"ready");
    for(auto u:{selected,rec,rest})for(auto x:u)within(x,-.35,.35,"storage bound");
    within(selected[0],-.165000001,.235000001,"x range");
    within(selected[1],-.095000001,.320000001,"y range");
    within(rest[1],-.045000001,.045000001,"idle low");
    Contract port("repeat.csv");
    extract(port,off,on,a,selected,rest,rec);
    stats("ports complete");
    puts("PASS local checks");

    // Current cost even while WL is moving. Here r.f is intrinsic.
    B all;
    for(auto r:on.kept(a)){
        B j=r->l->id-coefA*(r->f[1]-mv(5))-coefB*(r->f[0]-mv(5));
        all=hull(all,j);
    }
    within(all,-3,3,"ramp");
    // Head residual and off draw. At release all six low ports see
    // identical voltages and the same physical +30 mV access offset.
    B e,ii;
    for(int d=700;d<1100;d+=2)for(int s=-46;s<46;s+=2){
        auto b=span(d,d+2);
        auto p=accessBox({b,mv(30),extend(span(s,s+2))});
        ii=hull(ii,p.id);
        e=hull(e,p.qd-dec(.7977)*b-mv(80));
    }
    within(e,-.03,.03,"head charge");
    within(ii,0,.001,"head current");
    auto l=accessBox({mv(997),mv(30),0}),h=accessBox({mv(997),mv(30),1});
    B zh=-(h.qs-accessBox({1,0,1}).qs);
    B zl=l.qs-accessBox({1,0,0}).qs;
    B z=70*mv(297)+5*(l.qd-dec(.7977)*mv(997)+coefA*zl+coefB*zh);
    B x=70*mv(297)+l.qd-dec(.7977)*mv(997)-mv(80);
    within(z,21,21.4,"initial Z");
    within(x,20.76,20.82,"initial X");
    printf("Launch X %.8f %.8f Z %.8f %.8f ramp J %.7f %.7f head residual %.7f %.7f\n",
        x.lo,x.hi,z.lo,z.hi,all.lo,all.hi,e.lo,e.hi);
}

int main()try{
    setbuf(stdout,nullptr);
    auto w=initial();original=w;
    base();
    contacts.open("contacts.txt");
    bounds.open("bounds.txt");
    contacts << hexfloat;
    bounds << hexfloat;
    makeGrid();
    for(int s=0;s<=32;s++)w=contract(s,w);
    contacts.close(); bounds.close();
    require(contacts.good() && bounds.good(),"export");
    puts("PASS device intervals");
    return 0;
}catch(exception& e){fprintf(stderr,"REFUSED %s\n",e.what());return 1;}
