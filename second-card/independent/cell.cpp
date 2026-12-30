// Independent hold test: one cell, word line at zero, moving bit lines, budgeted random pulses. Search shifts can bunch pulses at time zero.
//   cell V L card faces B_fC traces climbs seed
#include "cell.hpp"
struct F192{double a,b,l,k,cap;};
struct HR{double slack=9,face=9;bool fail=false;double tx=-1;};
struct Pulse{double t,q;};
static mt19937_64 rg;
static double U(){return uniform_real_distribution<double>(0,1)(rg);}
struct HG{double of[6],x0[2];vector<Pulse>p[2];double rate[2];vector<array<double,3>>bl;double T;};
static double sn(double a,double b){double u=U();return u<.4?a:u>.6?b:a+(b-a)*U();}
// pulses with every closed 10 ps window carrying at most B (constant background included)
static void mkp(vector<Pulse>&p,double&rate,double B,double T){p.clear();rate=U()<.2?(U()<.5?-1:1)*B/10*U():0;double left=B-abs(rate)*10;double t=U()*5;double bias=U()<.6?1:U()<.5?-1:0;
  while(t<T){double used=0;for(auto&z:p)if(z.t>=t-10.0001)used+=abs(z.q);double room=left-used;double a=U()<.5?room:room*U();if(a>1e-9)p.push_back({t,(bias!=0&&U()<.85?bias:(U()<.5?-1:1))*a});double u=U();t+=u<.4?10.001:u<.6?1e-3+.05*U():u<.8?10.001*U():.5+3*U();}}
static HG fresh(double B,double T){HG h;h.T=T;for(double&o:h.of)o=sn(-.03,.03);for(double&z:h.x0)z=sn(-.00025,.00025);for(int i=0;i<2;i++)mkp(h.p[i],h.rate[i],B,T);
  double t=0;h.bl.push_back({0,U()<.5?0:V0,U()<.5?0:V0});while((t+=1+12*U())<T)h.bl.push_back({t,sn(0,V0),sn(0,V0)});return h;}
static HR runH(const HG&g,const vector<F192>&fs,double hm){
  HR R;double x[2]={V0+g.x0[0],g.x0[1]};CellOut c;double y0[4]={V0,0,0,0};cellEval(y0,0,g.of,c);double ref[2]={c.q[0],c.q[1]};
  size_t ib=0;double bl[2]={g.bl[0][1],g.bl[0][2]};size_t ip[2]={0,0};vector<double>M0(fs.size(),0.),M1(fs.size(),0.);
  auto ev=[&](){double y[4]={x[0],x[1],bl[0],bl[1]};cellEval(y,0,g.of,c);};
  auto solve=[&](const double*rhs,double hg)->bool{for(int it=0;it<60;it++){ev();double r0=rhs[0]-c.q[0]+hg*(c.f[0]+g.rate[0]),r1=rhs[1]-c.q[1]+hg*(c.f[1]+g.rate[1]);if(max(abs(r0),abs(r1))<1e-9)return true;
      double A=c.qv[0][0]-hg*c.fv[0][0],B=c.qv[0][1]-hg*c.fv[0][1],C=c.qv[1][0]-hg*c.fv[1][0],D_=c.qv[1][1]-hg*c.fv[1][1],de=A*D_-B*C;double d0=(D_*r0-B*r1)/de,d1=(A*r1-C*r0)/de;double m=max(abs(d0),abs(d1)),l=m>.1?.1/m:1;x[0]+=l*d0;x[1]+=l*d1;}return false;};
  double t=0;ev();double Q[2]={c.q[0],c.q[1]};
  auto look=[&](){double s=V0/2-max(V0-x[0],x[1]);if(s<R.slack)R.slack=s;if(s<=0&&R.tx<0)R.tx=t;double z0=-(c.q[0]-ref[0]),z1=c.q[1]-ref[1];
    for(size_t i=0;i<fs.size();i++)R.face=min(R.face,fs[i].k+abs(fs[i].a)*M0[i]+abs(fs[i].b)*M1[i]-fs[i].a*z0-fs[i].b*z1);};look();
  double h=.05;
  while(t<g.T){
    double nx=g.T;if(ib+1<g.bl.size())nx=min(nx,g.bl[ib+1][0]);for(int i:{0,1})if(ip[i]<g.p[i].size())nx=min(nx,g.p[i][ip[i]].t);
    if(nx<=t+1e-10){bool lineJump=ib+1<g.bl.size()&&g.bl[ib+1][0]<=t+1e-10;if(lineJump){++ib;bl[0]=g.bl[ib][1];bl[1]=g.bl[ib][2];}
      for(int i:{0,1})while(ip[i]<g.p[i].size()&&g.p[i][ip[i]].t<=t+1e-10){double q=g.p[i][ip[i]++].q;Q[i]+=q;auto&M=i?M1:M0;for(double&m:M)m+=abs(q);}
      if(!solve(Q,0)){R.fail=true;return R;}look();h=.03;continue;}
    double st=min(h,nx-t),hg=st*GAM;double sx[2]={x[0],x[1]};if(!solve(Q,hg)){x[0]=sx[0];x[1]=sx[1];h=st*.3;if(h<1e-6){R.fail=true;return R;}continue;}
    double R1[2];for(int i:{0,1})R1[i]=Q[i]+st*(1-GAM)*(c.f[i]+g.rate[i]);if(!solve(R1,hg)){x[0]=sx[0];x[1]=sx[1];h=st*.3;if(h<1e-6){R.fail=true;return R;}continue;}
    t+=st;if(nx-t<1e-10)t=nx;Q[0]=c.q[0];Q[1]=c.q[1];
    for(size_t i=0;i<fs.size();i++){double e=std::exp(-fs[i].l*st),w=(1-e)/fs[i].l;M0[i]=M0[i]*e+abs(g.rate[0])*w;M1[i]=M1[i]*e+abs(g.rate[1])*w;}
    look();h=min(hm,st*1.8);
  }
  return R;}
int main(int c,char**a){ // hold V L card faces B traces climbs seed
  V0=atof(a[1]);double L=atof(a[2]);Card k=loadCard(a[3]);NM=new Mos(k,0,L);PM=new Mos(k,1,L);vector<F192>fs;{ifstream f(a[4]);F192 q;while(f>>q.a>>q.b>>q.l>>q.k>>q.cap)fs.push_back(q);}
  double B=atof(a[5]);int N=atoi(a[6]),Cn=atoi(a[7]);rg.seed(atoi(a[8]));double T=60;
  if(N==0){ // the published adverse pulse, as the limit of its 0.001 ps path
    double back=atof(a[9]);double of[6]={-.03,.03,-.03,-.03,.03,-.03};double y[4]={V0,0,V0,0};CellOut p,q;cellEval(y,0,of,p);double w[4]={V0+back,V0/2+.001,V0,0};cellEval(w,0,of,q);
    printf("adverse pulse: charge needed H %.6f L %.6f fC to put L at %.4f V (half supply %.4f)\n",q.q[0]-p.q[0],q.q[1]-p.q[1],w[1],V0/2);return 0;}
  double bs=9,bf=9;int bad=0,cross=0,faceV=0,tot=0;HG best;
  auto note=[&](const HR&r){tot++;if(r.fail)bad++;else{bs=min(bs,r.slack);bf=min(bf,r.face);cross+=r.slack<=0;faceV+=r.face<=0;}};
  for(int i=0;i<N;i++){HG g=fresh(B,T);HR r=runH(g,fs,.5);double old=bs;note(r);if(!r.fail&&r.slack<=old)best=g;}
  double cur=bs;for(int i=0;i<Cn;i++){HG g=best,n=fresh(B,T);int w=int(U()*7);if(w==0)g.of[int(U()*6)]=sn(-.03,.03);else if(w==1){g.p[0]=n.p[0];g.rate[0]=n.rate[0];}else if(w==2){g.p[1]=n.p[1];g.rate[1]=n.rate[1];}else if(w==3)g.bl=n.bl;
    else if(w==4){double s=(U()-.5)*4;for(auto&z:g.p[int(U()*2)])z.t=max(0.,z.t+s);}else if(w==5){int j=int(U()*2);for(auto&z:g.p[j])z.q=-z.q;g.rate[j]=-g.rate[j];}else{int j=int(U()*2);g.p[j].clear();g.rate[j]=0;double t0=U()*10;double s=U()<.5?-1:1;for(double t=t0;t<T;t+=10.001)g.p[j].push_back({t,s*B});}
    HR r=runH(g,fs,.5);note(r);if(!r.fail&&r.slack<=cur){cur=r.slack;best=g;}}
  HR f=runH(best,fs,.05);
  printf("HOLD V %.2f B %.4f traces %d unfinished %d crossed half supply %d, left the certified faces %d; min slack to half supply %.4f V (fine step %.4f), min face slack %.5f fC\n",V0,B,tot,bad,cross,faceV,bs,f.slack,bf);
}
