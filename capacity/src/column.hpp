#pragma once
// Adapted from the read certificate. Both drain ranges now cover 700..1100 mV.
namespace spec {
constexpr int offset=30, window=10;
constexpr double storageShunt=.2, initial=.00025, nodeBudget=.05;
}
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
            for(int j=-zero[i];j*m<380;j++)xs[i].emplace_back(j*cacheStep,(j+1)*cacheStep);
        }
        require(xs[0].size()==120 && xs[1].size()==106,"grid dimensions");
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
                auto get=[&](int l,int h){
                    if(!i&&ports[i].empty())gates.emplace_back(l,h);
                    Port p=accessRange(s,700,1100,l,h);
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
    Atlas(Cell& g, Levels outer={}):cell(g){
        auto& gates=g.gates;
        int pairs=0;
        for(auto a:gates)for(auto b:gates)
            if(a.first<=b.second+60&&b.first<=a.second+60)pairs++;
        // Stream the K0 exclusion before storing active records to keep
        // the working set small. No filtering on the idle or fast tables.
        require(!g.on || outer.size()==faces.size(),"active levels");
        for(size_t i=0;i<outer.size();i++)outer[i]=(B(outer[i])+faces[i].allowance()).hi;
        tiles.reserve(g.on?350000:g.c.data.size()*pairs);
        size_t scanned=0;
        for(auto& t:g.c.data){
            auto &p=g.ports[0][t.index[0]],&q=g.ports[1][t.index[1]];
            for(int j=0;j<int(gates.size());j++)
                for(int k=0;k<int(gates.size());k++){
                    if(gates[j].first>gates[k].second+60||gates[k].first>gates[j].second+60)continue;
                    ++scanned;
                    Record row{&t,&p[j],&q[k],{t.z[0]+p[j].qs,t.z[1]+q[k].qs},
                          {t.f[0]+p[j].is,t.f[1]+q[k].is},g.on&&j>=g.cut&&k>=g.cut};
                    size_t face=0;
                    while(face<outer.size() && faces[face].dot(row.z).lo<=outer[face])++face;
                    if(face==outer.size())tiles.push_back(row);
                }
        }
        require(scanned==g.c.data.size()*pairs,"pair coverage");
        printf("port pairs times voltage tiles %zu\n",scanned);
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
    // Propose one full-drive contraction. Always verify it by audit.
    Levels focus(Levels k){
        auto a=kept(k);
        Levels next=k;
        for(int i=0;i<int(faces.size());i++){
            Face p=faces[i];
            for(double speed:{1.,.5,.25,.125,.0625,.03125,.015625,.0078125,.00390625,.001953125,.0009765625}){
                double level=max(-3.,k[i]-speed+.00001);
                for(auto t:a)if((p.dot(t->f)+p.threshold()+speed).hi>=0)
                    level=max(level,p.dot(t->z).hi+.00001);
                next[i]=min(next[i],level);
            }
        }
        return next;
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
        require(contacts>0 && slack>0,"missing or non-inward contacts");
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
