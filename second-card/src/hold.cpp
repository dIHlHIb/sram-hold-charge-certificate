// Bisects on a 0.001 fC grid and audits the accepted hold budget. Uses the published checker unchanged.
#define main published_main
#include "check.cpp"
#undef main
#include <cfenv>
int main(int argc,char** argv) try {
    require(argc==3,"hold mV prefix");
    require(fegetround()==FE_TONEAREST,"round");
    int v=atoi(argv[1]);
    Grid z(v,30);
    B ini[2]; require(init(z,ini),"start");
    z.cacheStep=.005;
    z.build(-.55,.51,.005,ini,true);
    Chart g(z);
    Set p=family(8,{.14,.21,.27,.35,.46,.65},3);
    auto test=[&](int tick){
        double b=tick/1000.;
        bool found=propose(g,p,b);
        bool ok=found&&audit(g,p,b,false);
        printf("test %d %d proposed %d accepted %d\n",v,tick,found,ok);
        fflush(stdout);
        return ok;
    };
    int lo=0,hi=3000;
    if(test(1254))lo=1254;else hi=1254;
    require(!test(hi),"increase upper bound");
    while(hi-lo>1){
        int m=(lo+hi)/2;
        if(test(m))lo=m;else hi=m;
    }
    require(lo>0&&!test(hi)&&test(lo),"boundary test");
    double b=lo/1000.;
    require(audit(g,p,b),"certificate");
    dump(argv[2],z,g,p,b);
    for(double more:{hi/1000.,b*1.01}){
        Set q=p;
        bool same=audit(g,p,more,false);
        bool other=propose(g,q,more)&&audit(g,q,more,false);
        printf("above %.9g same %d new %d\n",more,same,other);
        require(!same&&!other,"not rejected");
    }
    printf("PASS %d %d\n",v,lo);
    return 0;
} catch(exception& e){fprintf(stderr,"REFUSED %s\n",e.what());return 1;}
