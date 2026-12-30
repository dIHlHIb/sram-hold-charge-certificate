// Numerical counterexample search. Uses only the point specialization of
// the public device equations. No interval or certificate inputs here.
#include "point.hpp"
#include <deque>
#include <cstdint>

namespace {
struct Design {
    int n;
    double knee,zero,tol,Gmin,Gmax,Bmin,Bmax,gmin,gmax,kmin,kmax,offset,lag;
};
const Design options[]={
    {5,.8868,.8892,.0005,40,48,4.43,4.80,4.9,5.2,.047,.054,.00030,.045},
    {5,.8405,.8445,.001,18,22,2.80,2.89,4.9,5.2,.047,.054,.00030,.250},
    {9,.850,.860,.002,51,60,7.60,8,19,23,.085,.092,.00025,.0075},
    {12,.8415,.8455,.001,78,90,12.30,12.80,380,450,.081,.084,.00002,.005}
};
struct Group {
    int tap, lineL, count;
    bool active;
    // Gate shifts on n, p draining at H, n, p draining at L, access H, L.
    array<double,6> shift;
};
using Vec=array<double,16>; // four taps then H,L pairs for up to six groups
using Cmd=array<double,4>;
struct State { Vec charge{}, flow{}; };
struct Trial {
    int id, index, cycles, count, near, low0, low1, kind, corner;
    Design spec;
    bool baseline;
    double D,R,cap[4],init,edge,fall,level,phase,withdraw;
    vector<Group> rows;
    Vec v{};
    State prev;
    Cmd pole{};
    struct Sample { double t; Cmd c; };
    deque<Sample> hist;
    double minV=2,maxV=0,evalMin=2,evalMax=0,minH=2,maxL=0,rail=0,restore=0;
    double oldHit=-1;
    int steps=0;
    Trial(int design,int i) : id(design), index(i), spec(options[design]), baseline(i<0) {
        // Six targeted patterns for every split, then smaller selections.
        int a=max(i,0), mode=a%6;
        count=a<6*(spec.n+1)?spec.n:1+(a/6)%(spec.n-1);
        near=a<6*(spec.n+1)?a/6:(a*7+3)%(count+1);
        int far=count-near;
        low0=near; low1=far;
        if(mode==2||mode==3){ // just one low
            low0=near>0&&(mode==2||!far);
            low1=1-low0;
        }else if(mode==4){low0=near;low1=far/2;}
        else if(mode==5){low0=near/2;low1=far?1:0;}
        cycles=(mode==1||mode==3||mode==5)?2:1;
        D=(mode==1||mode==4)?110:80;
        kind=(a/6+mode)%3; // direct, pole, delay
        corner=mode==2||mode==3||mode==5?1:-1;
        R=mode==3?.001:mode==5?.010:.020;
        init=corner*.003;
        edge=mode==2?10:.01;
        fall=mode%2?.01:4;
        level=(mode==2||mode==3)?.98:1;
        phase=mode==0?-1:mode==1?9.9:mode==3?3.95:mode==4?0:9.8;
        withdraw=corner*.01;
        if(baseline){kind=0;init=-.003;}
        uint32_t seed=2027+31*a+design;
        auto sign=[&](){seed=1664525u*seed+1013904223u;return (seed>>31)?.03:-.03;};
        double cmin=100, cmax=0;
        for(int tap:{0,1}){
            int selected=tap?far:near, lows=tap?low1:low0;
            int n=(mode==1||mode==3||mode==5)?36:max(1,selected);
            auto add=[&](int line,int m,bool on){
                if(!m)return;
                array<double,6> b={-.03,-.03,.03,.03,.03,.03};
                if(mode==2||mode==3)b={.03,.03,-.03,-.03,-.03,-.03};
                if(mode>=4)for(auto &x:b)x=sign();
                rows.push_back({tap,line,m,on,b});
            };
            add(0,lows,true);add(1,selected-lows,true);add(mode==1?1:0,n-selected,false);
            for(int j:{tap,tap+2}){
                double c=(mode==2||mode==3)?82.6-.0646*n:70;
                cap[j]=c-.7977*n;
                if(mode>=4&&((j==0)||(j==3)))cap[j]+=2.45-.0646*n;
                cmin=min(cmin,cap[j]+.7977*n);
                cmax=max(cmax,cap[j]+.8623*n);
                v[j]=1+init;
            }
        }
        require(cmin>=70-1e-12 && cmax<=min(1.035*cmin,82.6)+1e-12,"matched load");
        for(int j=4;j<size();j+=2){
            v[j]=1+(baseline?0:-.00025);v[j+1]=baseline?0:.00025;
        }
        prev=devices(v,0);
    }
    int size()const{return 4+2*int(rows.size());}
    double wl(double t)const{
        if(t>=D)return level*max(0.,1-(t-D)/fall);
        if(index>=0&&index%6==3)return level*clamp((t-9.99)/.01,0.,1.);
        if(index>=0&&index%6==5){
            if(t<10)return .5-.5*cos(3.141592653589793*t*.9);
            return .99+.01*cos(3.141592653589793*(t-10));
        }
        return level*min(1.,t/edge);
    }
    State devices(const Vec& x,double gate)const{
        State s;
        for(int j=0;j<4;j++){
            s.charge[j]=cap[j]*x[j];
            s.flow[j]=(x[j^1]-x[j])/R;
        }
        int base=4;
        for(const auto& r:rows){
            for(int side:{0,1}){
                int a=base+side, other=base+1-side;
                s.charge[a]+=.2*x[a];
                for(int type:{0,1}){
                    double dir=type?-1:1;
                    Four u=at(type,dir*(x[a]-type),
                              dir*(x[other]+r.shift[2*side+type]-type),0);
                    s.charge[a]+=dir*u.q[0];s.charge[other]+=dir*u.q[1];
                    s.flow[a]-=dir*u.I(0);s.flow[other]-=dir*u.I(1);
                }
                int line=2*(r.lineL^(1-side))+r.tap;
                Four u=at(0,x[line],(r.active?gate:0)+r.shift[4+side],x[a]);
                s.charge[line]+=r.count*u.q[0];s.flow[line]-=r.count*u.I(0);
                s.charge[a]+=u.q[2];s.flow[a]-=u.I(2);
            }
            base+=2;
        }
        return s;
    }
    double cmd(int j,double b)const{
        if(baseline)return j%2?0:clamp(5*(1-b),-.05,.05)+3.25*clamp((.89-b)/.04,0.,1.);
        if(j%2&&id==0)return 0;
        bool high=corner>0;
        double G=high?spec.Gmax:spec.Gmin, B=high?spec.Bmax:spec.Bmin;
        double g=high?spec.gmax:spec.gmin, k=high?spec.kmax:spec.kmin;
        double u=spec.zero+corner*spec.tol;
        double boost=min(B,G*max(1-b,0.))*clamp((u-b)/(spec.zero-spec.knee),0.,1.);
        return boost+(high?.0005:0)+(j%2?0:clamp(g*(1+corner*spec.offset-b),high?-.043:-.05,k));
    }
    Cmd commands(const Vec& x)const{
        Cmd c{};for(int j=0;j<4;j++)c[j]=cmd(j,x[j]);return c;
    }
    // Integrated periodic rectangular inputs. Do not restart at phase boundaries.
    double exposure(double t)const{
        if(phase<0)return t;
        double z=t-phase, k=floor(z/10);
        return 10*k+100*clamp(z-10*k,0.,.1);
    }
    // Trapezoidal charge balance. Delays integrate the piecewise linear
    // interpolant. A pole uses its exact response to that interpolant.
    bool step(double start,double t,double h){
        bool on=t<D+fall-1e-9;
        Cmd c0=commands(v),fixed{},newPole=pole;
        double weight=h/2, decay=0, beta=0;
        for(int j=0;j<4;j++)fixed[j]=weight*c0[j];
        if(on&&kind==1){
            double tau=spec.lag;
            decay=exp(-h/tau);beta=1-tau*(1-decay)/h;
            weight-=tau*beta;
            for(int j=0;j<4;j++){
                newPole[j]=decay*pole[j]+(1-decay-beta)*c0[j];
                fixed[j]-=tau*(newPole[j]-pole[j]);
            }
        }else if(on&&kind==2){
            double left=t-spec.lag,right=left+h;
            fixed={};weight=0;
            while(hist.size()>1&&hist[1].t<=left)hist.pop_front();
            for(size_t i=0;i<hist.size();++i){
                const auto& a=hist[i];
                double end=i+1<hist.size()?hist[i+1].t:t+h;
                double lo=max(left,a.t),hi=min(right,end);
                if(hi<=lo)continue;
                double w=(hi-lo)*((hi+lo)*.5-a.t)/(end-a.t);
                for(int j=0;j<4;j++){
                    fixed[j]+=(hi-lo-w)*a.c[j];
                    if(i+1<hist.size())fixed[j]+=w*hist[i+1].c[j];
                }
                if(i+1==hist.size())weight=w;
            }
        }
        double spent=exposure(start+t+h)-exposure(start+t);
        Vec rhs=prev.charge;
        rhs[0]+=withdraw*spent;
        if(!baseline)rhs[2]-=.01*spent;
        for(int j=4;j<size();j+=2)if(rows[(j-4)/2].active){
            double u=-corner*.005*spent;
            rhs[j]+=u;rhs[j+1]-=u;
        }
        Vec y=v;
        double gate=wl(t+h);
        for(int it=0;it<36;it++){
            auto state=devices(y,gate);
            Vec r{};
            double norm=0;
            for(int j=0;j<size();j++){
                r[j]=rhs[j]-state.charge[j]+.5*h*(prev.flow[j]+state.flow[j]);
                if(j<4)r[j]+=on?fixed[j]+weight*cmd(j,y[j]):(j%2?0:20*h*(2-y[j]-v[j]));
                norm=max(norm,abs(r[j]));
            }
            if(norm<2e-10){
                prev=state;v=y;
                if(on&&kind==1)for(int j=0;j<4;j++)pole[j]=newPole[j]+beta*cmd(j,y[j]);
                if(on&&kind==2)hist.push_back({t+h,commands(y)});
                return true;
            }
            for(int j=4;j<size();j++)y[j]+=r[j]/5;
            for(int j:{0,2}){
                double w=h/(2*R);
                auto diag=[&](int k){
                    double grad=on?weight*(cmd(k,y[k]-1e-7)-cmd(k,y[k]+1e-7))/2e-7:(k%2?0:20*h);
                    double c=cap[k];
                    for(auto& row:rows)if(row.tap==k%2)c+=.82*row.count;
                    return c+w+grad;
                };
                double a=diag(j),b=diag(j+1),det=a*b-w*w;
                y[j]+=(b*r[j]+w*r[j+1])/det;
                y[j+1]+=(a*r[j+1]+w*r[j])/det;
            }
        }
        return false; // halve and retry
    }
    void run(double mesh){
        double period=D+fall+40;
        for(int rep=0;rep<cycles;rep++){
            pole={};pole[0]=pole[2]=corner>0?spec.kmax:-.05;
            hist={{-spec.lag,commands(v)},{0,commands(v)}};
            for(double t=0;t<period-1e-9;){
                double h=mesh;
                for(double knot:{edge,9.99,10.,80.,D,D+fall,period})
                    if(knot>t+1e-9)h=min(h,knot-t);
                while(!step(rep*period,t,h)){
                    h/=2; require(h>1e-6,"nonlinear inversion");
                }
                t+=h;steps++;
                for(int j=0;j<4;j++){
                    minV=min(minV,v[j]);maxV=max(maxV,v[j]);
                    if(t<=D+fall+1e-9){evalMin=min(evalMin,v[j]);evalMax=max(evalMax,v[j]);}
                    if(t>=period-1e-9)restore=max(restore,abs(v[j]-1));
                }
                for(int j=4;j<size();j++)rail=max(rail,abs(v[j]-(j%2?0.:1.)));
                if(t>=80-1e-9&&t<=D+1e-9){
                    if(low0+low1)maxL=max(maxL,v[0]);else minH=min(minH,v[0]);
                    if(low0+low1<count)maxL=max(maxL,v[2]);else minH=min(minH,v[2]);
                }
                if(minV<=.7||maxV>=1.1||rail>=.35){oldHit=t;return;}
            }
        }
    }
    void report(double mesh)const{
        printf("%d,%d,%d,%d,%d,%d,%d,%d,%.6f,%d,%.9f,%.9f,%.9f,%.9f,%.9f,%.9f,%.9f,%.9f,%.9f\n",
               id,index,count,near,low0,low1,kind,cycles,mesh,steps,evalMin,evalMax,minH,maxL,rail,restore,minV,maxV,oldHit);
        fflush(stdout);
    }
};
}
int main(int argc,char**argv){
    puts("design,index,n,near,nearL,farL,lag,cycles,step,steps,evalMin,evalMax,allH,anyL,storage,return,minV,maxV,stop");
    if(argc==4){
        int d=atoi(argv[1]),i=atoi(argv[2]);
        double mesh=atof(argv[3]);
        require(0<=d && d<4 && i>=-1 && i<6*(options[d].n+4) &&
                (i>=0||d==0) && 1e-6<=mesh && mesh<=.05,"invalid trial");
        Trial t(d,i);t.run(mesh);t.report(mesh);
    }else{
        Trial old(0,-1);old.run(.005);old.report(.005);
        for(int d=0;d<4;d++)for(int i=0;i<6*(options[d].n+4);i++){
            Trial x(d,i);x.run(.05);x.report(.05);
        }
    }
}
