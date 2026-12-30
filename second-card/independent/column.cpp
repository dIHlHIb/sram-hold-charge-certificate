// Independent integration of the 64-row column. Charge-conserving two-stage SDIRK with Newton.
// Own transistor law and card reader. The study's levels, ports and ready table are read only as claims to test.
//   column exit   V L card rows cap_mA end_ps idle_low [max_step]
//   column random V L card levels ports ready cap_mA keeper_mA G_mS traces seed
//   column hand   V L card levels ports ready cap_mA keeper_mA G_mS signal|quiet|floor|restart
//   column search V L card levels ports ready cap_mA keeper_mA G_mS traces seed objective
#include "cell.hpp"
struct Wave{vector<pair<double,double>>k;double at(double t)const{if(k.empty()||t<=k[0].first)return k.empty()?0:k[0].second;
  for(size_t i=1;i<k.size();i++)if(t<=k[i].first){double a=k[i-1].first,b=k[i].first;return b>a?k[i-1].second+(k[i].second-k[i-1].second)*(t-a)/(b-a):k[i].second;}return k.back().second;}};
struct Dist{int mode;double sign,phase,frac,B; // 0 constant, 1 periodic burst 10.001 apart, 2 half bursts alternating sign 5.001, 3 random-sign bursts, 4 none
  double rate(double)const{return mode==0?sign*B/10*frac:0;}
  bool burst(int n,double&t,double&q)const{if(mode==0||mode==4)return false;double T=mode==2?5.001:10.001;t=phase*T+n*T;
    q=mode==1?sign*B*frac:mode==2?((n&1)?-1:1)*sign*B*.5:((n*2654435761u>>7)&1?1:-1)*sign*B*frac;return true;}};
struct Pol{vector<pair<double,double>>k;double g=0; // evaluation policy in b*
  void at(double b,double&p,double&d)const{if(b<=k[0].first){p=k[0].second;d=0;return;}
   for(size_t i=1;i<k.size();i++)if(b<=k[i].first){double s=(k[i].second-k[i-1].second)/(k[i].first-k[i-1].first);p=k[i-1].second+s*(b-k[i-1].first);d=s;return;}p=k.back().second;d=0;}};
struct Row{double of[6];int side;int mult;double x0[2];Dist d[2];Wave w;double A[2];double ref[2];vector<int>sel;};
struct Op{double start,D,E,next;};
struct Claims{vector<array<double,2>>p;vector<vector<double>>K;double loadJ,la,lb,sigJ,sa,sb,idJ,ida,idc,w;bool on=false;}CL;
struct Res{double hi=9,floor=9,low=9,top=9,ret=9,guard=9,selH=-9,selL=-9,rdyH=-9,rdyL=-9,face0=9,faceR=9,faceI=9,load=9,sig=9,idle=9,exitA=-1;bool fail=false;double minS=9;double bend[2]={0,0};string why;};
static double dB(double b){return b+(1-V0);}
struct Sim{
  vector<Row>r;vector<Op>ops;double C[2];double b[2];Dist ld[2];Pol pol[2];double G=40;double tEnd;double hmax=.25;bool trace=false;bool hold=false;Wave bl[2];
  vector<array<double,2>>x;
  Res run(){
    int n=r.size();Res R;x.resize(n);vector<array<double,2>>Q(n);double QL[2];vector<CellOut>co(n);
    double B0[2]={b[0],b[1]};
    for(int i=0;i<n;i++){x[i]={V0+r[i].x0[0],r[i].x0[1]};r[i].A[0]=r[i].A[1]=0;
      // reference charge: inverters+shunt at the rails with offsets, access source at line=V, effective gate 0
      double xr[4]={V0,0,V0,V0};double o2[6];memcpy(o2,r[i].of,sizeof o2);CellOut c;o2[2]=0;o2[5]=0;cellEval(xr,0,o2,c);r[i].ref[0]=c.q[0];r[i].ref[1]=c.q[1];}
    double t=0;
    auto evalAll=[&](double tt){for(int i=0;i<n;i++){double y[4]={x[i][0],x[i][1],b[r[i].side],b[1-r[i].side]};cellEval(y,r[i].w.at(tt),r[i].of,co[i]);}};
    evalAll(0);
    auto grab=[&](){for(int j=0;j<2;j++)QL[j]=C[j]*b[j];for(int i=0;i<n;i++){Q[i]={co[i].q[0],co[i].q[1]};QL[r[i].side]+=r[i].mult*co[i].ql[0];QL[1-r[i].side]+=r[i].mult*co[i].ql[1];}};grab();
    // breakpoints
    vector<double>bp;for(auto&o:ops){for(double z:{o.start,o.start+10,o.start+50,o.start+o.D,o.E,o.E+16,o.E+24,o.next})bp.push_back(z);}
    for(auto&q:r)for(auto&k:q.w.k)bp.push_back(k.first);
    struct Bu{double t;int row,ch;double q;};vector<Bu>bu;
    auto addB=[&](const Dist&d,int row,int ch){double tt,q;for(int m=0;m<400;m++){if(!d.burst(m,tt,q)||tt>tEnd)break;bu.push_back({tt,row,ch,q});bp.push_back(tt);}};
    for(int i=0;i<n;i++)for(int c=0;c<2;c++)addB(r[i].d[c],i,c);for(int j=0;j<2;j++)addB(ld[j],-1,j);
    for(int j=0;j<2;j++)for(auto&k:bl[j].k)bp.push_back(k.first);
    bp.push_back(tEnd);sort(bp.begin(),bp.end());sort(bu.begin(),bu.end(),[](const Bu&a,const Bu&b){return a.t<b.t;});
    size_t ib=0,iu=0;double h=.01;
    auto opAt=[&](double tt,double tol)->int{int k=-1;for(size_t i=0;i<ops.size();i++)if(ops[i].start<=tt+tol)k=i;return k;};
    vector<array<double,2>>R0(n),F1(n);double RL[2],FL1[2];
    auto forces=[&](double tt,bool evalPhase,double*FL,double*dFL){for(int j=0;j<2;j++){double p,d;if(evalPhase)pol[j].at(dB(b[j]),p,d);else{p=G*(V0-b[j]);d=-G;}FL[j]=p+ld[j].rate(tt);dFL[j]=d;}
      for(int i=0;i<n;i++){FL[r[i].side]-=r[i].mult*co[i].il[0];FL[1-r[i].side]-=r[i].mult*co[i].il[1];}};
    // solve Q(v)=RHS+hg*F(v)
    auto solve=[&](double tt,double hg,bool ev)->bool{
      double last=1e9;
      for(int it=0;it<60;it++){
        if(hold)for(int j=0;j<2;j++)b[j]=bl[j].at(tt);
        evalAll(tt);double FL[2],dFL[2];forces(tt,ev,FL,dFL);
        double S[2][2]={{0,0},{0,0}},g[2];
        for(int j=0;j<2;j++){double ql=C[j]*b[j];S[j][j]=C[j]-hg*dFL[j];g[j]=-(ql-RL[j]-hg*FL[j]);}
        vector<array<double,2>>s0(n);vector<array<array<double,2>,2>>s1(n);double res=0;
        for(int i=0;i<n;i++){auto&c=co[i];int a=r[i].side;int li[2]={a,1-a};
          double A[2][2],Bm[2][2],rhs[2];
          for(int u=0;u<2;u++){rhs[u]=-(c.q[u]-R0[i][u]-hg*(c.f[u]+r[i].d[u].rate(tt)));res=max(res,abs(rhs[u]));
            for(int v=0;v<2;v++){A[u][v]=c.qv[u][v]-hg*c.fv[u][v];Bm[u][v]=c.qv[u][2+v]-hg*c.fv[u][2+v];}}
          double det=A[0][0]*A[1][1]-A[0][1]*A[1][0];double I[2][2]={{A[1][1]/det,-A[0][1]/det},{-A[1][0]/det,A[0][0]/det}};
          for(int u=0;u<2;u++){s0[i][u]=I[u][0]*rhs[0]+I[u][1]*rhs[1];for(int v=0;v<2;v++)s1[i][u][v]=I[u][0]*Bm[0][v]+I[u][1]*Bm[1][v];}
          if(!hold)for(int u=0;u<2;u++){int L=li[u];double m=r[i].mult;g[L]-=m*c.ql[u];
            double cc[4];for(int v=0;v<4;v++)cc[v]=m*(c.qlv[u][v]+hg*c.ilv[u][v]);
            S[L][li[u]]+=cc[2+u];
            for(int v=0;v<2;v++){g[L]-=cc[v]*s0[i][v];for(int w=0;w<2;w++)S[L][li[w]]-=cc[v]*s1[i][v][w];}}
        }
        double db[2]={0,0};
        if(!hold){double rl=0;for(int j=0;j<2;j++){double q=C[j]*b[j];double z=q-RL[j]-hg*FL[j];for(int i=0;i<n;i++)z+=r[i].mult*(r[i].side==j?co[i].ql[0]:co[i].ql[1]);rl=max(rl,abs(z));}res=max(res,rl*.1);
          double det=S[0][0]*S[1][1]-S[0][1]*S[1][0];db[0]=(g[0]*S[1][1]-g[1]*S[0][1])/det;db[1]=(g[1]*S[0][0]-g[0]*S[1][0])/det;}
        if(res<TOL)return true;
        double mx=max(abs(db[0]),abs(db[1]));vector<array<double,2>>dx(n);
        for(int i=0;i<n;i++){int li[2]={r[i].side,1-r[i].side};for(int u=0;u<2;u++){dx[i][u]=s0[i][u]-s1[i][u][0]*db[li[0]]-s1[i][u][1]*db[li[1]];mx=max(mx,abs(dx[i][u]));}}
        double lam=mx>.1?.1/mx:1;if(it>12)lam*=.5;if(it>30)lam*=.5;last=mx;
        for(int j=0;j<2;j++)b[j]+=lam*db[j];for(int i=0;i<n;i++)for(int u=0;u<2;u++)x[i][u]+=lam*dx[i][u];
        for(int i=0;i<n;i++)if(!(abs(x[i][0])<2.5&&abs(x[i][1])<2.5))return false;
        if(mx<1e-13&&it>3)return true;
      }
      return last<1e-7;
    };
    auto observe=[&](){
      int k=opAt(t,1e-9);
      for(int j=0;j<2&&!hold;j++){double bs=dB(b[j]);R.guard=min(R.guard,min(bs-.70,1.10-bs));
        if(k>=0){auto&o=ops[k];
          if(t<=o.E+1e-9){R.floor=min(R.floor,bs-.71);R.top=min(R.top,1.09-bs);
            if(t>=o.start+50-1e-9&&t<=o.start+o.D+1e-9){bool low=false;for(auto&q:r)for(int s:q.sel)if(s==k&&(1-q.side)==j)low=true;
              if(low)R.low=min(R.low,.93-bs);else R.hi=min(R.hi,bs-.97);}}
          else if(t>=o.E+24-1e-9)R.ret=min(R.ret,.003-abs(1-bs));}
        if(bs<.70&&R.exitA<0&&j==0)R.exitA=t;}
      for(int i=0;i<n;i++){double xh=V0-x[i][0],xl=x[i][1];R.minS=min(R.minS,V0/2-max(xh,xl));
        if(hold)continue;
        // phase of this row
        int st=0;double age=1e9;for(int s:r[i].sel){if(t>=ops[s].start-1e-9&&t<=ops[s].E+1e-9)st=1;else if(t>ops[s].E&&t<ops[s].next){age=t-ops[s].E;}}
        if(st){R.selH=max(R.selH,xh);R.selL=max(R.selL,xl);}else if(age>=16){R.rdyH=max(R.rdyH,xh);R.rdyL=max(R.rdyL,xl);}
        if(!CL.on)continue;
        auto&c=co[i];double z[2]={-(c.q[0]-r[i].ref[0]),c.q[1]-r[i].ref[1]};double F[2]={-c.f[0],c.f[1]};
        double&f=st?R.face0:age<16?R.faceR:R.faceI;
        for(size_t m=0;m<CL.p.size();m++){double K;if(st)K=CL.K[0][m];else if(age>=16)K=CL.K[16][m];else{int a=int(age);K=CL.K[a][m]+(age-a)*(CL.K[a+1][m]-CL.K[a][m]);}
          double pz=CL.p[m][0]*z[0]+CL.p[m][1]*z[1];f=min(f,K+abs(CL.p[m][0])*r[i].A[0]+abs(CL.p[m][1])*r[i].A[1]-pz);}
        double IL=c.il[1],IH=c.il[0];int Ls=1-r[i].side;
        if(st){auto&o=ops[k];if(dB(b[Ls])<=.85)R.load=min(R.load,CL.loadJ-(IL-CL.la*F[1]-CL.lb*F[0]));
          if(t>=o.start+10-1e-9&&t<=o.start+o.D+1e-9)R.sig=min(R.sig,(IL-CL.sa*F[1]-CL.sb*F[0])-CL.sigJ);}
        else if(age>=16){double u=z[1]>CL.idc?IL:IL-CL.ida*F[1]+.005*CL.ida;R.idle=min(R.idle,CL.idJ-max(u,IH));}
      }
      if(trace)printf("%.4f %.6f %.6f\n",t,dB(b[0]),dB(b[1]));
    };
    observe();
    while(t<tEnd-1e-9){
      while(ib<bp.size()&&bp[ib]<=t+1e-9)ib++;
      // bursts at t (applied as the limit of short pulses)
      bool any=false;while(iu<bu.size()&&bu[iu].t<=t+1e-9){auto&u=bu[iu++];if(u.row<0)QL[u.ch]+=u.q;else{Q[u.row][u.ch]+=u.q;r[u.row].A[u.ch]+=abs(u.q);}any=true;}
      int k=opAt(t,1e-9);bool ev=k>=0?t<ops[k].E-1e-9:false;
      if(any){R0=Q;RL[0]=QL[0];RL[1]=QL[1];if(!solve(t,0,ev)){R.fail=true;R.why="burst";return R;}observe();h=.06;}
      double lim=ib<bp.size()?bp[ib]-t:tEnd-t;double st=min(h,lim);if(lim-st<1e-6)st=lim;
      auto sx=x;double sb[2]={b[0],b[1]};bool ok=false;
      for(int tr=0;tr<12;tr++){
        double hg=st*GAM;R0=Q;RL[0]=QL[0];RL[1]=QL[1];
        ok=solve(t+hg,hg,ev);
        if(ok){double FL[2],dF[2];forces(t+hg,ev,FL,dF);
          for(int i=0;i<n;i++)for(int u=0;u<2;u++)R0[i][u]=Q[i][u]+st*(1-GAM)*(co[i].f[u]+r[i].d[u].rate(t+hg));
          for(int j=0;j<2;j++)RL[j]=QL[j]+st*(1-GAM)*FL[j];
          ok=solve(t+st,hg,ev);}
        if(ok)break;
        x=sx;b[0]=sb[0];b[1]=sb[1];st*=.3;
      }
      if(!ok){R.fail=true;R.why="step t="+to_string(t);return R;}
      t+=st;if(abs(st-lim)<1e-12)t=ib<bp.size()?bp[ib]:tEnd;
      grab();
      for(auto&q:r)for(int u=0;u<2;u++)q.A[u]=max(0.,q.A[u]+(abs(q.d[u].rate(t))-.005)*st);
      observe();if(R.exitA>0&&exitStop)break;
      h=min(hmax,max(st*2,.06));
    }
    R.bend[0]=b[0];R.bend[1]=b[1];return R;
  }
  bool exitStop=false;
};
// ---------- gene decoding: every decoded trace satisfies the stated contract
struct Rd{const Gene&g;size_t i=0;double u(){return g.at(i++);}double snap(double a,double b){double z=u();return z<.33?a:z>.67?b:a+(b-a)*(z-.33)/.34;}
  Dist dist(double B){Dist d;double m=u();d.mode=m<.25?0:m<.75?1:m<.87?2:m<.97?3:4;d.sign=u()<.5?-1:1;d.phase=u();double f=u();d.frac=f<.7?1:f;d.B=B;return d;}};
static const int IND=6,IDL=3,GL=9*(6+1+2+8)+3+3*6+3*IND*9+40;
static Pol policy(double kind,double M,double h){Pol p;double s=max(h,.06),e=.0005;
  if(kind<.35)p.k={{.5,M},{.89-e,M},{.89,s},{1.01-e,s},{1.01,-h}};
  else if(kind<.7)p.k={{.5,M},{.85,M},{.85+e,h},{.99,h},{.99+.004,-1.5}};
  else if(kind<.85){p.k={{.5,M},{.85,M},{.89,h},{1-.01,h},{1+.01,-h}};}
  else {double w=(kind-.85)/.15;p.k={{.5,M},{.85,M},{.85+w*.039+e,h+w*(s-h)},{.99,h+w*(s-h)},{1.01,-h}};}
  return p;}
static Sim decode(const Gene&g,double M,double h,double G0,int kfix){
  Sim s;Rd d{g};int rest=64-IND;
  s.C[0]=d.snap(90,110);s.C[1]=d.snap(90,110);s.b[0]=V0+d.snap(-.00299,.00299);s.b[1]=V0+d.snap(-.00299,.00299);
  s.pol[0]=policy(d.u(),M,h);s.pol[1]=policy(d.u(),M,h);double gg=d.u();s.G=gg<.75?G0:G0*(1+gg);
  s.ld[0]=d.dist(.10);s.ld[1]=d.dist(.10);
  double c1=d.u(),c2=d.u();int m1=1+int(c1*(rest-3)),m2=1+int(c2*(rest-m1-2));int mu[3]={m1,m2,rest-m1-m2};
  for(int i=0;i<IND+IDL;i++){Row r;for(double&o:r.of)o=d.snap(-.03,.03);r.side=d.u()<.5?0:1;for(double&z:r.x0)z=d.snap(-.00025,.00025);r.d[0]=d.dist(.05);r.d[1]=d.dist(.05);r.mult=i<IND?1:mu[i-IND];s.r.push_back(r);}
  double nu=d.u();int nops=nu<.55?1:nu<.85?2:3;double t=0;
  for(int o=0;o<3;o++){
    double a=d.u(),b=d.u(),c=d.u();Op op;op.start=t;op.D=a<.6?50:a<.95?50+100*(a-.6):85+(a-.95)*3000;double fall=b<.5?4:b<.75?.02:4*(b-.5);op.E=t+op.D+fall;op.next=op.E+(c<.7?24:24+60*(c-.7));
    double cu=d.u();int cnt=kfix?kfix:1+int(cu*3.999);int st=int(d.u()*IND)%IND;
    for(int i=0;i<IND;i++){double w[9];for(double&z:w)z=d.u();if(o>=nops)continue;int pos=(i-st+IND)%IND;if(pos>=cnt)continue;
      auto&r=s.r[i];r.sel.push_back(o);auto&k=r.w.k;double pl=w[1]<.4?V0:w[1]<.8?V0-.02:V0-.02*w[2];
      k.push_back({t,0});
      if(w[0]<.35)k.push_back({t+.05,pl});else if(w[0]<.6)k.push_back({t+10,pl});else if(w[0]<.8){k.push_back({t+9.9,0});k.push_back({t+10,pl});}
      else{double t1=t+.2+4*w[3];k.push_back({t1,V0*w[4]});k.push_back({t1+.2+2.5*w[5],V0*w[6]});k.push_back({t+8+2*w[7],pl});}
      if(w[8]>.7){double q=t+15;double z=pl;while(q<t+op.D-5){z=z>V0-.01?V0-.02:V0;k.push_back({q,k.back().second});k.push_back({q+.05,z});q+=5+w[3]*10;}}
      double last=k.back().second;k.push_back({t+op.D,last});
      if(w[2]<.5){double te=min(op.E,t+op.D+.02);k.push_back({te,0});}else if(w[2]<.8)k.push_back({op.E,0});else{if(op.E-.01>t+op.D)k.push_back({op.E-.01,V0});k.push_back({op.E,0});}
    }
    if(o<nops){s.ops.push_back(op);t=op.next;}
  }
  s.tEnd=t;return s;}
static void loadClaims(const string&lv,const string&pt,const string&il){
  ifstream f(lv);string l;getline(f,l);CL.K.assign(17,{});while(getline(f,l)){stringstream s(l);string c;vector<double>v;while(getline(s,c,','))v.push_back(stod(c));CL.p.push_back({v[0],v[1]});for(int i=0;i<17;i++)CL.K[i].push_back(v[2+i]);}
  map<string,array<double,2>>P;ifstream q(pt);getline(q,l);while(getline(q,l)){stringstream s(l);string a,b,c,d;getline(s,a,',');getline(s,b,',');getline(s,c,',');getline(s,d,',');P[a]={stod(c)*1e-9,stod(d)*1e-9};}
  CL.loadJ=P["load"][1];CL.la=round(P["load_a"][0])/1000;CL.lb=round(P["load_b"][0])/1000;CL.sigJ=P["signal"][0];CL.sa=round(P["signal_a"][0])/1000;CL.sb=round(P["signal_b"][0])/1000;
  ifstream w(il);while(getline(w,l)){int a,b;double c,d;if(sscanf(l.c_str(),"weight %d clip %d rate %lf width %lf",&a,&b,&c,&d)==4){CL.ida=a/1e4;CL.idc=b/1e3;CL.idJ=c*1e-9;CL.w=d*1e-9;}}
  CL.on=true;}
static const char*names[]={"low(.93-b*)","high(b*-.97)","floor(b*-.71)","top(1.09-b*)","return(3mV-|e|)","face K0 fC","face recov fC","face ready fC","load J mA","signal J mA","idle J mA"};
static vector<double> vec(const Res&r){return {r.low,r.hi,r.floor,r.top,r.ret,r.face0,r.faceR,r.faceI,r.load,r.sig,r.idle};}

// ---------- hand-built adversaries
static Row mkrow(int mask,int side,int mult){Row r;for(int i=0;i<6;i++)r.of[i]=(mask>>i&1)?.03:-.03;r.side=side;r.mult=mult;r.x0[0]=r.x0[1]=.00025;r.d[0]=r.d[1]={4,1,0,1,.05};return r;}
static Dist burstEnd(double tb,double sign,double B){Dist d;d.mode=1;d.sign=sign;d.frac=1;d.B=B;d.phase=fmod(tb,10.001)/10.001;return d;} // full budget every 10.001 ps, one landing at tb
static void hand(double M,double h,double G,const char*what){
  Res all;vector<double>best(11,99);string arg[11];int cnt=0,bad=0;double lowest=9;
  auto go=[&](Sim&s,const string&n){Res r=s.run();cnt++;if(r.fail){bad++;printf("unfinished %s %s\n",n.c_str(),r.why.c_str());return;}auto v=vec(r);for(int j=0;j<11;j++)if(v[j]<best[j]){best[j]=v[j];arg[j]=n;}lowest=min(lowest,r.guard);};
  string w=what;
  if(w=="signal"||w=="quiet"){
    // one slow low row and k-1 high rows on line A (signal), or all high (quiet)
    for(int k=1;k<=4;k++)for(int m=0;m<64;m+=1)for(int pl=0;pl<2;pl++){if(w=="quiet"&&(m%3))continue;
      Sim s;s.C[0]=w=="signal"?110:90;s.C[1]=100;double sg=w=="signal"?1:-1;s.b[0]=V0+sg*.00299;s.b[1]=V0;s.G=G;double D=w=="signal"?50:120;
      s.pol[0]=policy(w=="signal"?0:.5,M,h);s.pol[1]=policy(.8,M,h);
      double tb=w=="signal"?49.999:(pl?49.999:69.999);s.ld[0]=burstEnd(tb,sg,.10);s.ld[1]={4,1,0,1,.1};
      for(int i=0;i<k;i++){bool lo=w=="signal"&&i==0;Row r=mkrow(lo?m:(w=="quiet"?m:(m^63)),lo?1:0,1);r.sel={0};r.w.k={{0,0},{9.95,0},{10,pl?V0:V0-.02},{D,pl?V0:V0-.02},{D+.02,0}};
        r.d[0]=burstEnd(tb,lo?1:(sg>0?1:-1),.05);r.d[1]=burstEnd(tb,lo?1:-sg,.05);s.r.push_back(r);}
      Row z=mkrow(w=="signal"?0:63,w=="signal"?0:1,64-k);z.d[0]=burstEnd(tb,sg,.05);z.d[1]=burstEnd(tb,w=="signal"?1:-1,.05);s.r.push_back(z);
      s.ops={{0,D,D+4,D+28}};s.tEnd=D+28;go(s,w+" k="+to_string(k)+" mask="+to_string(m)+" pl="+to_string(pl));}
  } else if(w=="floor"||w=="restart"){
    for(int k=1;k<=4;k++)for(int m=0;m<64;m++)for(int c=0;c<2;c++){if(k<3&&(m%4))continue;double D=w=="floor"?300:60;if(w=="floor"&&(m%2))continue;
      Sim s;s.C[0]=s.C[1]=c?110:90;s.b[0]=V0-.00299;s.b[1]=V0+.00299;s.G=G;s.pol[0]=policy(.5,M,h);s.pol[1]=policy(0,M,h);
      double E=D+.02;double tb=w=="floor"?D-20.01:E+23.999;s.ld[0]=burstEnd(tb,-1,.10);s.ld[1]=burstEnd(tb,1,.10);
      Row r=mkrow(m^(4|32),1,k);r.sel={0};r.w.k={{0,0},{.05,V0},{D,V0},{E,0}};r.d[0]=burstEnd(tb,1,.05);r.d[1]=burstEnd(tb,-1,.05);s.r.push_back(r);
      Row z=mkrow(63,1,64-k);z.d[0]=burstEnd(tb,-1,.05);z.d[1]=burstEnd(tb,1,.05);s.r.push_back(z);
      s.ops={{0,D,E,E+26}};s.tEnd=E+26;go(s,w+" k="+to_string(k)+" mask="+to_string(m)+" C="+to_string(int(s.C[0])));}
  }
  printf("HAND %s M %.3f traces %d unfinished %d, guard slack %.4f\n",what,M,cnt,bad,lowest);for(int j=0;j<11;j++)printf("  min slack %-16s %-12.6g %s\n",names[j],best[j],arg[j].c_str());
}
int main(int c,char**a){
  string mode=a[1];V0=atof(a[2]);double L=atof(a[3]);Card k=loadCard(a[4]);NM=new Mos(k,0,L);PM=new Mos(k,1,L);
  if(mode=="hand"){loadClaims(a[5],a[6],a[7]);hand(atof(a[8]),atof(a[9]),atof(a[10]),a[11]);return 0;}
  if(mode=="random"||mode=="search"){
    loadClaims(a[5],a[6],a[7]);double M=atof(a[8]),h=atof(a[9]),G=atof(a[10]);int N=atoi(a[11]);unsigned seed=atoi(a[12]);
    mt19937_64 rg(seed);uniform_real_distribution<double>U(0,1);vector<double>best(11,99);double sH=-9,sL=-9,rH=-9,rL=-9,gd=9;int bad=0,viol=0;
    auto fresh=[&](){Gene g(GL);for(double&z:g)z=U(rg);return g;};
    auto evalG=[&](const Gene&g,double hm=.25){Sim s=decode(g,M,h,G,0);s.hmax=hm;return s.run();};
    if(mode=="random"){for(int i=0;i<N;i++){Res r=evalG(fresh());if(r.fail){bad++;printf("unfinished %d %s\n",i,r.why.c_str());continue;}auto v=vec(r);bool vi=r.guard<=0;for(int j=0;j<11;j++){best[j]=min(best[j],v[j]);vi|=v[j]<0;}viol+=vi;if(vi){printf("VIOLATION trace %d:",i);for(double z:v)printf(" %.6g",z);puts("");}
        sH=max(sH,r.selH);sL=max(sL,r.selL);rH=max(rH,r.rdyH);rL=max(rL,r.rdyL);gd=min(gd,r.guard);if(i%50==49){printf("done %d\n",i+1);fflush(stdout);}}
      printf("RANDOM M %.3f traces %d unfinished %d with any violation %d\n",M,N,bad,viol);}
    else{int tot=0;for(int obj=c>13?atoi(a[13]):0;obj<(c>13?atoi(a[13])+1:11);obj++){Gene bg;double bv=1e9;for(int i=0;i<N/4;i++){Gene g=fresh();Res r=evalG(g);tot++;if(r.fail){bad++;continue;}auto v=vec(r);bool vi=false;for(int j=0;j<11;j++){best[j]=min(best[j],v[j]);vi|=v[j]<0;}viol+=vi;if(v[obj]<bv){bv=v[obj];bg=g;}}
        for(int i=0;i<N-N/4;i++){Gene g=bg;int m=1+int(U(rg)*U(rg)*14);for(int q=0;q<m;q++){int w=int(U(rg)*g.size())%g.size();g[w]=U(rg)<.7?U(rg):min(1.,max(0.,g[w]+.1*(U(rg)-.5)));}
          Res r=evalG(g);tot++;if(r.fail){bad++;continue;}auto v=vec(r);bool vi=false;for(int j=0;j<11;j++){best[j]=min(best[j],v[j]);vi|=v[j]<0;}viol+=vi;if(v[obj]<=bv){bv=v[obj];bg=g;}
          sH=max(sH,r.selH);sL=max(sL,r.selL);rH=max(rH,r.rdyH);rL=max(rL,r.rdyL);gd=min(gd,r.guard);}
        Res f=evalG(bg,.05);printf("objective %-16s worst %.6g, same trace at 0.05 ps %.6g\n",names[obj],bv,vec(f)[obj]);fflush(stdout);}
      printf("SEARCH M %.3f traces %d unfinished %d with any violation %d\n",M,tot,bad,viol);}
    for(int j=0;j<11;j++)printf("  min slack %-16s %.6g\n",names[j],best[j]);
    printf("  max storage error selected H %.4f L %.4f ready H %.4f L %.4f V, guard slack %.4f V\n",sH,sL,rH,rL,gd);
  } else if(mode=="exit"){ // unanimous fast rows, cap M
    int kk=atoi(a[5]);double M=atof(a[6]),D=atof(a[7]);int idleL=atoi(a[8]);double hm=c>9?atof(a[9]):.25;
    Sim s;s.hmax=hm;s.C[0]=s.C[1]=90;s.b[0]=s.b[1]=V0;Row q;double of[6]={-.03,-.03,.03,.03,.03,.03};memcpy(q.of,of,sizeof of);q.side=1;q.mult=kk;q.x0[0]=q.x0[1]=0;q.d[0]={0,1,0,1,.05};q.d[1]={0,-1,0,1,.05};q.sel={0};q.w.k={{0,0},{10,V0},{D,V0},{D+4,0}};s.r.push_back(q);
    Row z;for(double&o:z.of)o=idleL?.03:-.03;z.side=idleL?1:0;z.mult=64-kk;z.x0[0]=z.x0[1]=0;z.d[0]=z.d[1]={4,1,0,1,.05};s.r.push_back(z);
    s.ld[0]={0,-1,0,1,.10};s.ld[1]={4,1,0,1,.10};s.pol[0].k={{.5,M},{1.0,M},{1.05,0},{1.2,-1}};s.pol[1].k={{.5,M},{.9,M},{1.0,0},{1.1,-M}};
    s.ops={{0,D,D+4,D+4}};s.tEnd=D;s.exitStop=true;Res r=s.run();
    printf("rows %d cap %.3f idle_low_on_line %d: line b* at end %.5f, leaves 0.70 at %.2f ps%s, storage max H %.4f L %.4f\n",kk,M,idleL,dB(s.b[0]),r.exitA,r.exitA<0?" (never)":"",r.selH,r.selL);
  }
}
