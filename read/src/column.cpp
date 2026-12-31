#include "contract.hpp"
#include "enclose.hpp"
namespace C=spec;
#include <fstream>
#include <iomanip>
#include <sstream>
#include <cfenv>


// Voltages in V, charge in fC, currents in mA and time in ps.
// i=0 deviation 1-H, i=1 deviation L. All ranges are closed.
B span(int a,int b){return hull(mv(a),mv(b));}
B extend(B a){return a+sym(2e-12);}
int sign(int i){return i?1:-1;}
struct Port {
    B qs,is,qd,id,ss,sd,dd,ds,net; // physical Q,I and derivatives (s=storage, d=line)
    void add(const Port &b){
        qs=hull(qs,b.qs); is=hull(is,b.is); qd=hull(qd,b.qd); id=hull(id,b.id);
        ss=hull(ss,b.ss); sd=hull(sd,b.sd); dd=hull(dd,b.dd); ds=hull(ds,b.ds); net=hull(net,b.net);
    }
};
struct Accum {
    bool empty=true;
    Port p;
    void push(Port q){if(empty)p=q;else p.add(q);empty=false;}
    Port get(){require(!empty,"empty union");return p;}
};
Port accessBox(Box input,int depth=0){
    Accum a;
    auto put=[&](const Four &f,Box b,Point o){
        B c=full(f.core,b,o);
        auto& s=f.q[2];auto& d=f.q[0];
        a.push({full(s,b,o),current(f,2,c),full(d,b,o),current(f,0,c),s.p[2],s.p[0],d.p[0],d.p[2],f.rest[0]+f.rest[2]});
    };
    try {
        pieces(0,input,put);
        Port p=a.get();
        require(p.ss.lo>p.sd.mag()&&p.dd.lo>p.ds.mag()&&width(p.qs)<.07,"refine");
        return p;
    }
    catch(runtime_error& e){
        if(depth>=12){
            fprintf(stderr,"unsupported D %.5f G %.5f S %.5f\n",input[0].mid(),input[1].mid(),input[2].mid());
            throw;
        }
        int k=0;
        for(int j:{1,2})if(width(input[j])>width(input[k])*(k==0?.22:1.0))k=j;
        Box other=input;
        other[k].lo=input[k].hi=input[k].mid();
        auto p=accessBox(input,depth+1);p.add(accessBox(other,depth+1));return p;
    }
}
Port accessRange(B s,int dmin,int dmax,int gmin,int gmax){
    Accum a;
    for(int g=gmin;g<gmax;g+=10)for(int d=dmin;d<=dmax;d+=40){
        a.push(accessBox({span(d,min(d+40,dmax)),span(g,min(g+10,gmax)),extend(s)}));
        if(d+40>=dmax)break;
    }
    return a.get();
}
struct State {
    B v[2],z[2],f[2],slack[2];
    int index[2];
    bool edge;
};
struct Core:Law {
    vector<B> xs[2];
    vector<State> data;
    int zero[2];
    State& at(int i,int j){return data[i*xs[1].size()+j];}
    Core(int m):Law(1000,C::offset) {
        cacheStep=m*.001;
        for(int i:{0,1}){
            zero[i]=(i?150:220)/m;
            for(int j=-zero[i];j*m<(i?380:320);j++)xs[i].emplace_back(j*cacheStep,(j+1)*cacheStep);
        }
        require(xs[0].size()==108 && xs[1].size()==106,"grid dimensions");
        for(int i:{0,1}){
            require(xs[i][zero[i]].lo==0,"grid origin");
            for(size_t j=1;j<xs[i].size();j++)
                require(xs[i][j-1].hi==xs[i][j].lo,"grid gap");
        }
        using Pair=array<B,2>;
        vector<array<Pair,2>> grad;
        for(int a=0;a<int(xs[0].size());a++)for(int b=0;b<int(xs[1].size());b++){
            State t;
            t.edge=false;
            array<Pair,2> jac;
            t.index[0]=a;t.index[1]=b;
            t.v[0]=xs[0][a];t.v[1]=xs[1][b];
            for(int i:{0,1}){
                int j=t.index[i];
                t.edge|=j==0||j+1==int(xs[i].size());
                Row r=row(i,t.v[i],t.v[1-i],Row{});
                require(r.ok,"inverter range");
                t.f[i]=r.f;
                t.slack[i]=r.d-r.g.mag();
                jac[i][i]=r.d;jac[i][1-i]=r.g;
            }
            data.push_back(t);
            grad.push_back(jac);
        }
        // Integral along both orders of coordinate segments, relative to
        // the exact rail state at the same inverter offsets. Include the shunt.
        for(int r:{0,1})for(int lead:{0,1}){
            auto ref=[&](int i,int j)->State&{return lead?at(j,i):at(i,j);};
            auto walk=[&](int coord,auto get,auto put){
                for(int dir:{-1,1}){
                    B sum=0;
                    for(int j=zero[coord]-(dir<0);j>=0&&j<int(xs[coord].size());j+=dir){
                        B x=xs[coord][j];
                        B dz=dir*(B(x.hi)-x.lo)*grad[&get(j)-data.data()][r][coord];
                        put(j,hull(sum,sum+dz));
                        sum=sum+dz;
                    }
                }
            };
            walk(lead,[&](int i)->State&{return ref(i,zero[1-lead]);},[&](int i,B u){
                walk(1-lead,[&](int j)->State&{return ref(i,j);},[&](int j,B v){
                    B &z=ref(i,j).z[r];
                    z=lead?meet(z,u+v):u+v;
                });
            });
        }
        stats("inverters");
    }
};
const B budget=dec(C::nodeBudget),rate=budget/C::window;
struct Cell {
    Core& c;
    bool on;
    vector<vector<Port>> ports[2];
    vector<pair<int,int>> gates;
    Port ref[2];
    int cut=0;
    double storage=100, line=100;
    Cell(Core& grid,bool active):c(grid),on(active){
        for(int i:{0,1}){
            ref[i]=accessBox({1,0,1-i});
            for(B x:c.xs[i]){
                B s=c.phys(i,x);
                // Band the two effective gate voltages (WL plus offsets).
                // Only H has the tighter assumed bit-line lower bound in read.
                auto get=[&](int l,int h){
                    if(!i&&ports[i].empty())gates.emplace_back(l,h);
                    Port p=accessRange(s,on&&!i?C::highFloor:C::lowFloor,C::lineTop,l,h);
                    // Store relative signed charge and current INTO this
                    // deviation coordinate. Drain values stay physical.
                    p.qs=sign(i)*(p.qs-ref[i].qs);
                    p.is=-sign(i)*p.is;
                    line=min(line,(p.dd-p.ds.mag()).lo);
                    return p;
                };
                vector<Port> v{get(-30,30)};
                if(on){
                    for(int g=30;g<950;g+=40)v.push_back(get(g,g+40));
                    cut=int(v.size());
                    for(int g=950;g<1030;g+=20)v.push_back(get(g,g+20));
                }
                ports[i].push_back(v);
            }
        }
        require(gates.front().first==-30&&gates.back().second==(on?1030:30),"gate endpoints");
        for(int j=1;j<int(gates.size());j++)require(gates[j-1].second==gates[j].first,"gate gap");
        if(on)require(gates.at(cut).first==950,"plateau range");
        for(auto& t:c.data)for(int i:{0,1})for(auto& p:ports[i][t.index[i]])
            storage=min(storage,(t.slack[i]+p.ss-p.sd.mag()).lo);
        printf("%s min diagonal slacks storage %.1074g line/device %.1074g\n",on?"active":"idle",storage,line);
        stats("ports");
        require(storage>0&&line>0,"inverse");
    }
};
using Two=array<B,2>;
struct Face {
    double x,y;
    double dot(double a,double b)const{return x*a+y*b;}
    B dot(Two a)const{return x*a[0]+y*a[1];}
    B norm()const{return B(abs(x))+abs(y);}
    B allowance()const{return norm()*budget;}
    B threshold()const{return norm()*rate;}
};
vector<Face> faces;
using Levels=vector<double>;

struct Record {
    State* t;
    const Port *h,*l;
    Two z,f;
    bool plateau;
};
struct Atlas {
    Cell& cell;
    vector<Record> tiles;
    Atlas(Cell& g):cell(g){
        auto& gates=g.gates;
        int pairs=0;
        for(auto a:gates)for(auto b:gates)
            if(a.first<=b.second+60&&b.first<=a.second+60)pairs++;
        tiles.reserve(g.c.data.size()*pairs);
        for(auto& t:g.c.data){
            auto &p=g.ports[0][t.index[0]],&q=g.ports[1][t.index[1]];
            for(int j=0;j<int(gates.size());j++)
                for(int k=0;k<int(gates.size());k++){
                    if(gates[j].first>gates[k].second+60||gates[k].first>gates[j].second+60)continue;
                    tiles.push_back({&t,&p[j],&q[k],{t.z[0]+p[j].qs,t.z[1]+q[k].qs},
                          {t.f[0]+p[j].is,t.f[1]+q[k].is},g.on&&j>=g.cut&&k>=g.cut});
                }
        }
        printf("port pairs times voltage tiles %zu\n",tiles.size());
    }
    // Only the lower endpoint of a face can exclude the entire box.
    vector<Record*> kept(Levels k){
        for(int i=0;i<int(k.size());i++)k[i]=(B(k[i])+faces[i].allowance()).hi;
        vector<Record*> a;
        for(auto& u:tiles){
            int i=0;
            while(i<int(k.size())&&faces[i].dot(u.z).lo<=k[i])i++;
            if(i==int(k.size()))a.push_back(&u);
        }
        return a;
    }
    // Trusted check. A linearly moving threshold from k to target in 1 ps.
    // For a fixed invariant use target == k.
    Two audit(const Levels& k,const Levels& target,const string& label){
        auto a=kept(k);
        require(!a.empty(),"no kept states");
        double slack=100;
        Two ext{};
        int contacts=0;
        for(auto t:a){
            require(!t->t->edge,"touches voltage domain boundary");
            for(int i:{0,1})ext[i]=hull(ext[i],t->t->v[i]);
            for(int i=0;i<int(faces.size());i++){
                require(k[i]>=target[i],"level ordering");
                Face p=faces[i];
                if(p.dot(t->z).hi<target[i])continue;
                contacts++;
                B residual=p.dot(t->f)+p.threshold()+(B(k[i])-target[i]);
                slack=min(slack,-residual.hi);
                if(residual.hi>=0){
                    printf("%s face %d from %.1074g to %.1074g residual %.1074g\n",label.c_str(),i,k[i],target[i],residual.hi);
                    throw runtime_error("outward drift");
                }
            }
        }
        printf("%-10s kept %zu drift_checks %d min_margin %.1074g mA x [%.1074g,%.1074g] y [%.1074g,%.1074g]\n",label.c_str(),a.size(),contacts,slack,ext[0].lo,ext[0].hi,ext[1].lo,ext[1].hi);
        require(slack>up(C::faceMargin),"insufficient drift margin");
        return ext;
    }
    // Gate offsets remain fixed. Test port derivatives over the entire
    // intervening voltage interval, including any gaps between kept tiles.
    Port idleBounds(int side,B x){
        Accum all;
        for(int j=0;j<int(cell.c.xs[side].size());j++){
            B y=cell.c.xs[side][j];
            if(y.hi>=x.lo&&y.lo<=x.hi)all.push(cell.ports[side][j][0]);
        }
        return all.get();
    }
};
void within(B x,double a,double b,const char* why){
    // Allow a zero endpoint exactly. Otherwise compare against the inward
    // endpoints of enclosures of the written decimal constants.
    if(!(x.lo>=(a==0?0:up(a))&&x.hi<=(b==0?0:down(b)))){
        printf("%s [%.1074g,%.1074g] vs [%.1074g,%.1074g]\n",why,x.lo,x.hi,a,b);
        throw runtime_error("port bound");
    }
}
void start(Cell& off,Levels k){
    Law& c=off.c;
    B x=sym(up(C::initial));
    Two z;
    double margin=100;
    for(int i:{0,1}){
        auto p=accessRange(c.phys(i,x),997,1003,-30,30);
        Row inv=c.row(i,x,x,Row{});
        require(inv.ok,"initial slopes");
        z[i]=inv.d*x+inv.g*x+sign(i)*(p.qs-off.ref[i].qs);
        for(int dir:{-1,1}){
            // For a possible equilibrium the lines are clamped at 1 V.
            B v=dir*dec(C::initial);
            auto q=accessRange(c.phys(i,v),1000,1000,-30,30);
            Row r=c.row(i,v,x,Row{});
            require(r.ok,"initial current");
            margin=min(margin,(-dir*(r.f-sign(i)*q.is)).lo);
        }
    }
    for(int i=0;i<int(faces.size());i++)require(faces[i].dot(z).hi<k[i],"start charge");
    require(margin>0,"DC margin");
    printf("initial |z| %.1074g %.1074g fC, DC inward margin %.1074g mA\n",z[0].mag(),z[1].mag(),margin);
}

void contracts(Atlas& off, Atlas& on, const Levels& a, const Levels& k, Two idle,Two recovery){
    for(int i:{0,1}){
        auto p=off.idleBounds(i,idle[i]);
        auto r=off.idleBounds(i,recovery[i]);
        printf("off %d Id [%.1074g,%.1074g] dd [%.1074g,%.1074g] |ds| %.1074g, recovery Id [%.1074g,%.1074g] dd [%.1074g,%.1074g] |ds| %.1074g\n",
               i,p.id.lo,p.id.hi,p.dd.lo,p.dd.hi,p.ds.mag(),r.id.lo,r.id.hi,r.dd.lo,r.dd.hi,r.ds.mag());
        within(idle[i],-C::readyDev,C::readyDev,"idle excursion");
        within(p.id,0,C::idleMax,"idle drain");
        if(!i)within(p.id,0,C::highMax,"idle high drain");
        within(p.dd,C::slopeMin,C::slopeMax,"idle capacitance");
        within(p.dd,C::senseMin,C::senseMax,"tight idle capacitance");
        within(p.ds,-C::crossReady,C::crossReady,"idle cross");
        within(recovery[i],-C::recoverDev,C::recoverDev,"recovery excursion");
        within(r.id,0,C::recoverMax,"recovering drain");
        within(r.dd,C::slopeMin,C::slopeMax,"recovery capacitance");
        within(r.ds,-C::crossRecover,C::crossRecover,"recovery cross");
    }
    // Absolute charge at release, on the one cell that is about to be read.
    Accum init;
    for(int i:{0,1}){
        auto p=accessRange(off.cell.c.phys(i,idle[i]),997,1003,-30,30);
        init.push(p);
    }
    printf("release drain charge [%.1074g,%.1074g]\n",init.get().qd.lo,init.get().qd.hi);
    within(init.get().qd,C::startQMin,C::startQMax,"release Qd");
    within(B(-k[3],k[1])+sym(budget.hi),-C::readyZ,C::readyZ,"idle zL");
    within(B(-a[3],a[1])+sym(budget.hi),C::zMin,C::zMax,"active zL");

    auto kept=on.kept(a);
    for(bool plateau:{false,true}){
        Accum h,l;
        B mix;
        for(auto t:kept)if(!plateau||t->plateau){
            // D - (1/2) F_L. Cancel the channel term symbolically using
            // D+S before taking intervals, preserving the terminal relation.
            B res=C::baseAlpha*(t->l->id+t->l->net-t->t->f[1]);
            mix=h.empty?res:hull(mix,res);
            h.push(*t->h);l.push(*t->l);
        }
        auto p=h.get(),q=l.get();
        printf("%s HId [%.1074g,%.1074g] LId [%.1074g,%.1074g] HQd [%.1074g,%.1074g] LQd [%.1074g,%.1074g] Id-.5F [%.1074g,%.1074g]\n",
               plateau?"plateau":"all WL",p.id.lo,p.id.hi,q.id.lo,q.id.hi,p.qd.lo,p.qd.hi,q.qd.lo,q.qd.hi,mix.lo,mix.hi);
        within(p.id,-C::highMax,C::highMax,"high Id");
        within(q.id,0,C::lowMax,"low Id");
        within(p.qd,C::highQMin,plateau?C::flatQHigh:C::evalQMax,"high Qd");
        within(q.qd,C::lowQMin,C::evalQMax,"low Qd");
        within(mix,plateau?C::mixMin:-3,C::mixMax,"compensated current");
    }
}
struct Extrema {
    B x;
    int count=0;
    void add(B y){x=count?hull(x,y):y;++count;}
    void show(const char *name){
        require(count>0,"empty test");
        printf("%s records %d [%.1074g,%.1074g]\n",name,count,x.lo,x.hi);
    }
};
B compensated(const Port &p,B inv,double alpha){
    B a=dec(alpha);
    return (1-a)*p.id+a*(p.net-inv);
}
// The opposite-pattern example has both access gates at exactly 950 mV.
// Retain the original tile test and narrow just the currents and drain charges.
void slowCorner(Atlas& on,const Levels& levels){
    Cell& cell=on.cell;
    Core& c=cell.c;
    int k=cell.cut;
    vector<Port> narrow[2];
    for(int i:{0,1})for(auto x:c.xs[i]){
        Accum port;
        for(int d=i?C::lowFloor:C::highFloor;d<C::lineTop;d+=10)
            port.push(accessBox({span(d,d+10),mv(C::plateauMin-C::offset),extend(c.phys(i,x))}));
        narrow[i].push_back(port.get());
    }
    Extrema mix,h,l;
    for(auto t:on.kept(levels)){
        State& r=*t->t;
        if(t->h!=&cell.ports[0][r.index[0]][k]||t->l!=&cell.ports[1][r.index[1]][k])continue;
        auto &a=narrow[0][r.index[0]],&b=narrow[1][r.index[1]];
        B f=0;
        // Contributions to L from its own drains and the opposite gates.
        for(int pol:{0,1})for(int gate:{0,1}){
            int i=1-gate;
            B d=c.norm(pol,c.phys(i,r.v[i]));
            B g=c.norm(pol,c.phys(gate,r.v[gate])+mv(i?-C::offset:C::offset));
            auto e=c.range(pol,{extend(d),extend(g),0},false);
            require(e.ok,"fixed offset");
            f=f+(pol?1:-1)*e.t[gate].f;
        }
        h.add(a.qd);l.add(b.qd);
        mix.add(compensated(b,meet(f,r.f[1]),C::slowAlpha));
    }
    mix.show("corner mix");h.show("corner QH");l.show("corner QL");
    require(mix.count==2281 && mix.x.hi<down(C::slowMix) &&
            h.x.lo>up(C::slowQH) && l.x.hi<down(C::slowQL),"early corner");
}

// Re-enclose the L port on the prefix justified in PROOF section 5.
// Work on a copy so no restricted fact can enter the flight checks.
void restricted(Atlas& off,Atlas& on,const Levels& ready,const Levels& levels){
    Extrema leak,pre,flat,restore,h,l;
    for(auto t:off.kept(ready))
        leak.add(t->l->id-dec(C::idleAlpha)*t->f[1]);
    leak.show("idle compensated leakage");
    require(leak.count==242 && leak.x.hi<down(C::idleMix),"idle compensation");
    Cell& cell=on.cell;
    auto port=cell.ports[1];
    for(size_t j=0;j<port.size();j++)for(size_t g=0;g<cell.gates.size();g++){
        auto gate=cell.gates[g];
        auto b=accessRange(cell.c.xs[1][j],C::prefixFloor,C::lineTop,gate.first,gate.second);
        auto &out=port[j][g];
        out.qs=meet(out.qs,b.qs-cell.ref[1].qs);
        out.is=meet(out.is,-b.is);
        out.id=meet(out.id,b.id);out.qd=meet(out.qd,b.qd);out.net=meet(out.net,b.net);
    }
    int count=0;
    Levels lim=levels;
    for(size_t i=0;i<lim.size();i++)lim[i]=(B(lim[i])+faces[i].allowance()).hi;
    for(auto t:on.kept(levels)){
        State& r=*t->t;
        int j=r.index[1];
        auto& b=port[j].at(t->l-cell.ports[1][j].data());
        B y=r.z[1]+b.qs;
        size_t i=0;
        while(i<lim.size()&&faces[i].dot(Two{t->z[0],y}).lo<=lim[i])++i;
        if(i<lim.size())continue;
        ++count;
        B mix=compensated(b,r.f[1],C::readAlpha);
        if(y.hi>=down(C::crossingZ))pre.add(mix);
        if(t->plateau){
            flat.add(mix);
            if(y.lo<=0)restore.add(r.f[1]+b.is);
            h.add(t->h->qd);l.add(b.qd);
        }
    }
    printf("restricted kept %d\n",count);
    pre.show("above crossing");flat.show("restricted plateau");restore.show("nonpositive z");
    h.show("restricted QH");l.show("restricted QL");
    require(count==333477 && flat.count==36395,"restricted coverage");
    require(pre.x.lo>=0 && flat.x.lo>up(C::readMix) && restore.x.lo>up(C::restore) &&
            h.x.hi<down(C::readQH) && l.x.lo>up(C::readQL),"restricted bounds");
}

// Parse levels as binary64 witnesses. Directions and all assumptions fixed.
vector<Levels> replay(const char* path){
    ifstream in(path);
    string line;
    require(bool(getline(in,line)),"missing header");
    string header="pH,pL";
    for(int i=0;i<=16;i++)header+=",K"+to_string(i);
    require(line==header,"header mismatch");
    vector<Levels> layers(17);
    for(auto p:faces){
        require(bool(getline(in,line)),"missing face");
        istringstream row(line);
        char comma;
        double x,y;
        require(bool(row>>x>>comma>>y)&&comma==','&&x==p.x&&y==p.y,"direction");
        for(auto& k:layers){
            double z;
            require(bool(row>>comma>>z)&&comma==','&&z>=0&&z<10,"bad level");
            k.push_back(z);
        }
        require(!(row>>comma),"excess level");
    }
    require(!getline(in,line),"excess face");
    return layers;
}
int main(int argc,char**argv)try{
    require(fegetround()==FE_TONEAREST,"rounding mode");
    require(argc==4,"usage: column levels contract receipt");
    ifstream contract(argv[2],ios::binary);
    string bytes((istreambuf_iterator<char>(contract)),{});
    require(bytes==C::text,"contract mismatch");
    faces={{1,0},{0,1},{-1,0},{0,-1}};
    for(int j=1;j<8;j++)for(int a:{1,-1})for(int b:{1,-1})
        faces.push_back({a*j/8.,b*(8-j)/8.});
    auto layers=replay(argv[1]);
    Core c(5);
    Cell idle(c,false),active(c,true);
    Atlas off(idle),on(active);
    require(off.tiles.size()==11448 && on.tiles.size()==1625616,"coverage");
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
    for(auto u:{selected,rec,rest})for(auto x:u)within(x,-C::railLimit,C::railLimit,"storage bound");
    contracts(off,on,a,k,rest,rec);
    slowCorner(on,a);
    restricted(off,on,k,a);
    stats("end");
    ofstream out(argv[3],ios::binary);
    out<<C::text;
    out.close();
    require(out.good(),"receipt");
    return 0;
}catch(exception& e){printf("REFUSED %s\n",e.what());return 1;}
