// Construct a finite-time counterexample to the half-supply guarantee.
// All voltages and currents use the same law as the hold grid. No ODE solver.
// The signed voltages x = t/T * w prescribe the required external currents
// u = dz/dt - f. The two bit lines are fixed at their own stored rails.
#include "enclose.hpp"
#include <cfenv>
using Pair=array<B,2>;
struct Contribution {
    Pair q{}, slope{}, f{};
    void add(const Contribution& r){
        for(int i:{0,1}){
            q[i]=q[i]+r.q[i]; slope[i]=slope[i]+r.slope[i]; f[i]=f[i]+r.f[i];
        }
    }
};
struct Path {
    Law c;
    Pair w;
    Path(int v,int first,int back):c(v,30){
        w[first]=c.V/2+mv(1);
        w[1-first]=-mv(back);
    }
    // i=0 high, i=1 low. k=0,1 inverter n,p, k=2 access.
    Contribution term(int i,int k,int off,B s){
        int j=1-i;
        B a=c.phys(i,w[i]*s),b=c.phys(j,w[j]*s);
        int sign=(i?1:-1)*(k==1?-1:1);
        Contribution z;
        bool acc=k==2;
        Box box=acc ? Box{i?B(0):c.V,mv(off),a}
                :Box{c.norm(k,a),c.norm(k,b+mv(off)),0};
        auto r=c.range(k==1,box,acc);
        require(r.ok,"unsupported path");
        auto d=r.t[0];
        z.q[i]=sign*d.q;
        z.slope[i]=d.d*w[i]-(acc?B(0):d.g*w[j]);z.f[i]=-sign*d.f;
        if(!acc){
            auto g=r.t[1];
            z.q[j]=-sign*g.q;
            z.slope[j]=g.d*w[j]-g.g*w[i];z.f[j]=sign*g.f;
        }
        return z;
    }
    Contribution all(int mask,B s){
        Contribution z;
        for(int i:{0,1}){
            z.q[i]=dec(.2)*w[i]*s;z.slope[i]=dec(.2)*w[i];
        }
        for(int m=0;m<6;m++)z.add(term(m/3,m%3,(mask>>m&1)?30:-30,s));
        return z;
    }
    // The search is not used as evidence. Try both signs of each offset.
    pair<double,int> search(){
        Contribution parts[6][2];
        for(int m=0;m<6;m++)for(int t:{0,1}){
            auto& v=parts[m][t];
            v=term(m/3,m%3,t?30:-30,1);
            auto other=term(m/3,m%3,t?30:-30,0);
            for(int i:{0,1})v.q[i]=v.q[i]-other.q[i];
        }
        pair<double,int> best{999,0};
        for(int mask=0;mask<64;mask++){
            Pair z{dec(.2)*w[0],dec(.2)*w[1]};
            for(int m=0;m<6;m++)for(int i:{0,1})
                z[i]=z[i]+parts[m][mask>>m&1].q[i];
            best=min(best,make_pair(max(z[0].mag(),z[1].mag()),mask));
        }
        return best;
    }
    void check(int mask,int n){
        B time=dec(.001);
        Pair direct{},drift{},integrated{};
        bool mono[2]={true,true};
        auto z0=all(mask,0),z1=all(mask,1);
        for(int j=0;j<n;j++){
            B s=hull(B(j)/n,B(j+1)/n);
            auto r=all(mask,s);
            for(int i:{0,1}){
                mono[i]&=(w[i].lo>0?r.slope[i].lo>0:r.slope[i].hi<0);
                direct[i]=direct[i]+B((r.slope[i]-time*r.f[i]).mag())/n;
                drift[i]=drift[i]+time*r.f[i].mag()/n;
                integrated[i]=integrated[i]+r.slope[i]/n;
            }
        }
        double worst=0;
        for(int i:{0,1}){
            B dz=z1.q[i]-z0.q[i];
            meet(integrated[i],dz);
            double via=mono[i]?(B(dz.mag())+drift[i]).hi:direct[i].hi;
            worst=max(worst,min(via,direct[i].hi));
            printf("node %d monotone %d dz [%.12g,%.12g] drift <= %.12g direct %.12g via %.12g\n",
                   i,mono[i],dz.lo,dz.hi,drift[i].hi,direct[i].hi,via);
        }
        B scaled=B(worst)*1000000;
        printf("slabs %d outward_micro_fC %.0f\n",n,ceil(scaled.hi));
    }
};
int main(int argc,char**argv) try{
    require(argc==2&&fegetround()==FE_TONEAREST,"usage: pulse mV");
    int v=atoi(argv[1]);
    for(int i:{0,1}){
        double best=100;
        int chosen=-1,mask=-1;
        for(int back=0;back<=540;back+=2){
            try{
                auto [y,t]=Path(v,i,back).search();
                if(y<best){best=y;chosen=back;mask=t;}
            }catch(runtime_error&){continue;}
        }
        require(chosen>=0,"no candidate");
        printf("V %d first %d back_mV %d mask %d proposed %.9g\n",v,i,chosen,mask,best);
        Path p(v,i,chosen);
        p.check(mask,256);p.check(mask,512);
    }
    return 0;
}catch(exception& e){printf("REFUSED %s\n",e.what());return 1;}
