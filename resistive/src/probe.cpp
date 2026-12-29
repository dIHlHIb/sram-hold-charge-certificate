// Local extensions of the multirow interval experiment. All outputs are port bounds.
#define main reference_main
#include "ports.cpp"
#undef main

// Subtract a reference linear drain capacitance before taking the interval hull.
struct Hull {
    bool empty=true;
    B value;
    void add(B b){value=empty?b:hull(value,b);empty=false;}
};
void residual(Hull& result,Box box,int depth=0){
    auto take=[&](const Four& f,Box b,Point o){
        J drain(b[0],B(o[0]),{1,0,0});
        result.add(full(f.q[0]-J(mv(820))*drain,b,o));
    };
    try{pieces(0,box,take);}
    catch(runtime_error&){
        if(depth>=12)throw;
        int k=0;
        for(int j:{1,2})if(width(box[j])>width(box[k])*(k==0?.22:1.0))k=j;
        Box other=box;
        other[k].lo=box[k].hi=box[k].mid();
        residual(result,box,depth+1);
        residual(result,other,depth+1);
    }
}
void experiment(Atlas& on,const Levels& k,const char* out){
    Cell& cell=on.cell;
    auto rows=on.kept(k);
    map<tuple<int,int,int>,Hull> table;
    Hull all[2],plateau[2],mixed;
    Hull keep;
    require(rows.size()==344393,"active record count");
    map<pair<int,int>,Port> below;
    ofstream file(out,ios::binary);
    for(auto r:rows){
        for(int i:{0,1}){
            auto& t=*r->t;
            int j=t.index[i],l=(i?r->l:r->h)-cell.ports[i][j].data();
            auto& q=table[{i,j,l}];
            if(q.empty){
                auto [a,b]=cell.gates.at(l);
                B s=extend(cell.c.phys(i,t.v[i]));
                for(int g=a;g<b;g+=10)for(int d=700;d<1100;d+=40)
                    residual(q,{span(d,d+40),span(g,g+10),s});
                require(!q.empty,"charge coverage");
            }
            all[i].add(q.value);
            if(r->plateau)plateau[i].add(q.value);
            if(i){
                B zh=meet(r->z[0],B(-k[2],k[0])+sym(budget.hi));
                B zl=meet(r->z[1],B(-k[3],k[1])+sym(budget.hi));
                B z=mv(514)*zl+mv(166)*zh;
                mixed.add(q.value+z);
                if(!below.count({j,l})){
                    auto [a,b]=cell.gates.at(l);
                    below[{j,l}]=accessRange(cell.c.phys(1,t.v[1]),700,850,a,b);
                }
                auto& p=below.at({j,l});
                if(p.id.hi>down(.769066387))keep.add(z);
                // Private export. Preserve the six independent closed intervals.
                for(B v:{zl,zh,q.value,p.id,p.net-t.f[1],r->f[0]}){
                    B w=v*1000000000;
                    require(w.mag()<1e12,"range");
                    int64_t ends[]={int64_t(floor(w.lo)),int64_t(ceil(w.hi))};
                    file.write(reinterpret_cast<char*>(ends),sizeof(ends));
                }
            }
        }
    }
    file.close();
    require(file.good(),"record output");
    auto inside=[](Hull& x,int64_t a,int64_t b){
        require(!x.empty,"empty hull");
        B v=x.value*1000000000;
        require(a<=floor(v.lo) && ceil(v.hi)<=b,"residual bound");
    };
    inside(all[0],-300000000,80000000);
    inside(all[1],-372494000,79314000);
    inside(plateau[0],-300000000,-197000000);
    inside(plateau[1],-372494000,-206625000);
    inside(mixed,-590570000,887138000);
    inside(keep,-227025000,660347221);
    puts("residual checks complete");
}
int main(int argc,char**argv)try{
    require(argc==4,"provide levels, base receipt and record destination");
    volatile double tiny=numeric_limits<double>::min();
    require(fegetround()==FE_TONEAREST && tiny*.5>0,"arithmetic environment");
    Core c(5); Cell idle(c,false),active(c,true);
    faces={{1,0},{0,1},{-1,0},{0,-1}};
    for(int j=1;j<8;j++)for(int a:{1,-1})for(int b:{1,-1})
        faces.push_back({a*j/8.,b*(8-j)/8.});
    auto layers=replay(argv[1]);
    Atlas off(idle),on(active,layers.front());
    auto& a=layers.front(); auto& k=layers.back();
    start(idle,k);
    auto selected=on.audit(a,a,"selected");
    Two rec{};
    for(int i=0;i<16;i++){
        auto u=off.audit(layers[i],layers[i+1],"idle "+to_string(i));
        for(int j:{0,1})rec[j]=hull(rec[j],u[j]);
    }
    auto rest=off.audit(k,k,"ready");
    for(auto u:{selected,rec,rest})for(auto x:u)within(x,-.35,.35,"storage bound");
    Contract port(argv[2]);extract(port,off,on,a,selected,rest,rec);
    stats("ports complete");puts("PASS local checks");
    experiment(on,a,argv[3]);
    return 0;
}catch(exception& e){printf("REFUSED %s\n",e.what());return 1;}
