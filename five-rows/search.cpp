// Numerical discovery only. Integrate terminal charges by explicit Euler,
// inverting the full nonlinear charge map after each step.
#include "point.hpp"
#include <string>
using Vec=array<double,16>;
struct Group{int tap,bit,n; bool active;};
struct Trial {
  vector<Group> groups;
  int n[2]{};
  int method=0, phase=-1, sub=10;
  double rise=.2, load=70, bstart=.997, cap=3.30, R=.020;
  // The loaded line 0 goes to L for bit 0. Add one off row at an empty tap.
  Trial(int k,int a,int b){
    for(int i:{0,1}){
      int m=i?5-k:k,l=i?b:a;
      n[i]=max(1,m);
      if(l)groups.push_back({i,0,l,true});
      if(m-l)groups.push_back({i,1,m-l,true});
      if(!m)groups.push_back({i,0,1,false});
    }
  }
  int count(){return 4+2*groups.size();}
  Vec chargeterms(Vec x, double wl, Vec& f){
    f={};Vec q{};
    for(int j=0;j<4;++j){
      q[j]=(load-.7977*n[j%2])*x[j];
      f[j]=(x[j^1]-x[j])/R;
    }
    int s=4;
    for(auto [i,bit,m,on]:groups){
      for(int a:{0,1}){
        int d=s+a,g=s+1-a,l=2*(bit^(1-a))+i;
        q[d]+=.2*x[d];
        for(int p:{0,1}){
          int sign=1-2*p;
          auto u=at(p,sign*(x[d]-p),sign*(x[g]+(a?.03:-.03)-p),0);
          q[d]+=sign*u.q[0];q[g]+=sign*u.q[1];
          f[d]-=sign*u.I(0);f[g]-=sign*u.I(1);
        }
        auto v=at(0,x[l],(on?wl:0)+.03,x[d]);
        q[d]+=v.q[2];q[l]+=m*v.q[0];
        f[d]-=v.I(2);f[l]-=m*v.I(0);
      }
      s+=2;
    }
    return q;
  }
  double cmd(double b){
    return clamp(5*(1-b),-.05,.05)+(cap-.05)*clamp((.89-b)/.04,0.,1.);
  }
  double run(bool verbose=false){
    Vec x{},f{},q{};
    int N=count();
    for(int j=0;j<N;++j)x[j]=j<4?bstart:1-j%2;
    q=chargeterms(x,0,f);
    double dt=1./sub, p[2]={-.05,-.05};
    vector<Vec> history;
    double first=81, low=2;
    for(int k=0;k<=80*sub;++k){
      double t=k*dt;
      history.push_back(x);
      low=min({low,x[0],x[1],x[2],x[3]});
      if(low<=.70 && first>80)first=t;
      if(verbose && k%(sub*5)==0)printf("t %5.2f  head %.8f  far %.8f  opposite %.8f  H %.8f L %.8f\n",t,x[0],x[1],x[2],x[N-2],x[N-1]);
      if(k==80*sub || first<=80)break;
      for(int m:{0,1}){
        double v=cmd(history[method==1?max(0,k-sub):k][2*m]);
        f[2*m]+=method==2?p[m]:method==3&&m==0?cap:method==4&&m==0?(x[0]>=.89?.06:cap):v;
        p[m]+=dt*(v-p[m])/2;
      }
      // Saturate each budget, either continuously or with a 0.2 ps
      // rectangular pulse repeated every 10 ps.
      double scale=phase<0?1:((k-phase*sub+10*sub)%(10*sub)<sub/5?50:0);
      f[0]-=.01*scale;
      for(int j=4;j<N;++j) if(groups[(j-4)/2].active) f[j]+=(j%2?-.005:.005)*scale;
      for(int j=0;j<N;++j)q[j]+=dt*f[j];
      for(int it=0;;++it){
        Vec z=chargeterms(x,min(1.,(k+1)*dt/rise),f);
        double err=0;
        for(int j=0;j<N;++j){
          double y=(q[j]-z[j])/(j<4?load:5.);
          err=max(err,abs(y));
        }
        if(err<(verbose?1e-11:1e-8))break;
        require(it<60,"inverse");
        for(int j=0;j<N;++j)x[j]+=(q[j]-z[j])/(j<4?load:5.);
      }
    }
    if(!verbose) printf("%.2f,%.8f,%.8f,%.8f,%.8f,%.8f\n",first,low,x[0],x[1],x[2],x[3]);
    return first;
  }
};
int main(int argc,char**argv){
  if(argc>1){
    Trial t(0,0,5);
    t.method=atoi(argv[1]);t.sub=argc>2?atoi(argv[2]):20;
    if(argc>3)t.rise=atof(argv[3]);
    if(argc>4)t.cap=atof(argv[4]);
    printf("case %d sub %d rise %.6f cap %.6f\n",t.method,t.sub,t.rise,t.cap);
    double exit_ps=t.run(true);printf("first <=0.70 (81 if absent) %.6f\n",exit_ps);
  }else{
    puts("head_count,head_L,far_L,phase,first_exit_or_81,minV,head0,far0,head1,far1");
    for(int k=0;k<=5;++k)for(int a=0;a<=k;++a)for(int b=0;b<=5-k;++b){
      Trial t(k,a,b);
      for(t.phase=-1;t.phase<10;++t.phase){
        printf("%d,%d,%d,%d,",k,a,b,t.phase);t.run();
      }
      fflush(stdout);
    }
  }
}
