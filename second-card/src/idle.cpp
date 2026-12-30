// Ready-row leakage with the clipped charge potential of PROOF.md §4.
// Recheck at zero WL only. The adapted column checker verifies entry into K16.
#include "column.hpp"
int main(int argc,char**argv)try{
    require(argc==2,"idle levels");
    faces={{1,0},{0,1},{-1,0},{0,-1}};
    for(int j=1;j<8;j++)for(int a:{1,-1})for(int b:{1,-1})
        faces.push_back({a*j/8.,b*(8-j)/8.});
    auto ready=replay(argv[1]).back();
    Core c(5);Cell idle(c,false);Atlas off(idle);
    auto rest=off.audit(ready,ready,"ready");
    auto rows=off.kept(ready);
    double best=1,burst=0;int weight=0,clip=0;
    for(int n=0;n<=80;n++)for(int m=-150;m<=180;m+=10){
        B w=B(n)/10000,u=mv(m);double mx=0;
        if(u.lo< -ready[3])continue;
        for(auto r:rows){
            mx=max(mx,r->h->id.hi);
            if(r->z[1].hi>=u.lo)mx=max(mx,r->l->id.hi);
            if(r->z[1].lo<=u.hi)
                mx=max(mx,((1-w)*r->l->id+w*(r->l->net-r->t->f[1]+rate)).hi);
        }
        if(mx<best){
            best=mx;weight=n;clip=m;burst=(w*(u+budget+ready[3])).hi;
        }
    }
    auto comp=B(best)+rate*weight/10000;
    printf("weight %d clip %d compNano %.0f widthNano %.0f\n",weight,clip,
         ceil((comp*1000000000).hi),ceil((B(burst)*1000000000).hi));
    return 0;
}catch(exception& e){printf("REFUSED %s\n",e.what());return 1;}
