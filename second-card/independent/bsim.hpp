// Independent floating-point transistor law, written from the BSIM4 equations
// (capMod 2 with CV charge mode 1, mobMod 0, rdsMod 0, igcMod 1, igbMod 1, diode mode 1, 40/60 partition).
// Dual numbers carry derivatives with respect to the three voltages (d,g,s) relative to the body.
#pragma once
#include <cmath>
#include <map>
#include <string>
#include <fstream>
#include <sstream>
#include <vector>
#include <stdexcept>
#include <algorithm>
struct D{ double v; double d[3]; D(double x=0):v(x),d{0,0,0}{} };
static inline D mk(double v,const D&a,double s){D r(v);for(int i=0;i<3;i++)r.d[i]=s*a.d[i];return r;}
static inline D operator+(const D&a,const D&b){D r(a.v+b.v);for(int i=0;i<3;i++)r.d[i]=a.d[i]+b.d[i];return r;}
static inline D operator-(const D&a,const D&b){D r(a.v-b.v);for(int i=0;i<3;i++)r.d[i]=a.d[i]-b.d[i];return r;}
static inline D operator-(const D&a){return mk(-a.v,a,-1);}
static inline D operator*(const D&a,const D&b){D r(a.v*b.v);for(int i=0;i<3;i++)r.d[i]=a.d[i]*b.v+a.v*b.d[i];return r;}
static inline D operator/(const D&a,const D&b){double q=a.v/b.v,w=1/b.v;D r(q);for(int i=0;i<3;i++)r.d[i]=(a.d[i]-q*b.d[i])*w;return r;}
static inline D sqrt(const D&a){double r=std::sqrt(a.v);return mk(r,a,.5/r);}
static inline D exp(const D&a){double r=std::exp(a.v);return mk(r,a,r);}
static inline D log(const D&a){return mk(std::log(a.v),a,1/a.v);}
static inline D powd(const D&a,double p){double r=std::pow(a.v,p);return mk(r,a,p*r/a.v);}
static const double XMAX=5.834617425e14,XMIN=1.713908431e-15,XT=34.;
static inline D cexp(const D&a){ if(a.v>XT)return D(XMAX); if(a.v<-XT)return D(XMIN); return exp(a);}
static inline D softplus(const D&x){ if(x.v>XT)return x; if(x.v<-XT)return D(std::log(1+XMIN)); return log(D(1)+exp(x)); }
struct Card{ std::map<std::string,double> m[2]; };
inline Card loadCard(const char*fn){
  std::ifstream f(fn); if(!f)throw std::runtime_error("card"); Card c; int k=-1; std::string line;
  while(std::getline(f,line)){
    if(line.empty()||line[0]=='*')continue;
    for(char&ch:line){ch=tolower((unsigned char)ch);if(ch=='='||ch=='+'&&(&ch==&line[0]))ch=(ch=='='?'=':' ');}
    std::string t;for(char ch:line){if(ch=='='){t+=" = ";}else t+=ch;}
    std::istringstream s(t);std::vector<std::string>w;std::string x;while(s>>x)w.push_back(x);
    if(!w.empty()&&w[0]==".model"){k=w.at(2)=="nmos"?0:1;}
    if(k<0)continue;
    for(size_t i=1;i+1<w.size();i++)if(w[i]=="=")c.m[k][w[i-1]]=std::stod(w[i+1]);
  }
  return c;
}
struct Out{ D qd,qg,qs,qb; D id,ig,is,ib; }; // fC, mA, currents INTO the terminal
struct Mos{
  int type; std::map<std::string,double> P;
  double W=1e-6,Lg,Leff,Weff,coxe,coxp,Vtm,ni,phi,sphi,vbi,Xdep0,litl,ldeb,acdeT,vfbzb,vth0,vfb,k1,k2,mstar,Rds,cf,vfbsd,
     Isd,Iss,AD=1e-13,AS=1.1e-13,PDx=.3e-6,PSx=.2e-6,theta0,thetaR,tmpL,vt2,polyK,cdep0;
  double g(const char*n)const{auto i=P.find(n);if(i==P.end())throw std::runtime_error(std::string("missing ")+n);return i->second;}
  static double th(double x){double e=std::exp(x);double t=e-1;return e/(t*t+2*e*XMIN);}
  // cached
  double toxe,toxp,nfactor,dvt1,dvt2,dvtp0,dvtp1,voff,voffcv,eta0,xj,keta,ags,ua,ub,u0,vsat,pclm,pdiblcb,pvag,delta,pscbe1,pscbe2,fprout,pdits,pditsd,pditsl,
    alpha0,alpha1,beta0,agidl,bgidl,cgidl,egidl,aigc,bigc,cigc,aigsd,bigsd,cigsd,cgdo,cgso,cgdl,cgsl,ckd,cks,moin,jt[2][3],cj[2][3],mjsw,cgbo,
    aa,ba,ca,na,ai,bi,ci,nin,ei,lint,cvfac;
  Mos(const Card&c,int t,double L):type(t),P(c.m[t]),Lg(L){
    double q=1.60219e-19,es=1.03594e-10,e0=8.85418e-12,T=300.15,kq=8.617087e-5;
    double epsox=g("epsrox")*e0; toxe=g("toxe");toxp=g("toxp");lint=g("lint");
    Leff=Lg+g("xl")-2*lint;Weff=W-2*g("wint");coxe=epsox/toxe;coxp=epsox/toxp;
    if(g("toxm")!=toxe||g("toxref")!=toxe)throw std::runtime_error("tox refs");
    Vtm=kq*T;double Eg=1.16-7.02e-4*T*T/(T+1108.);ni=1.45e10*std::exp(21.5565981-Eg/(2*Vtm));
    double nd=g("ndep"),nsd=g("nsd"),ng=g("ngate");
    phi=Vtm*std::log(nd/ni)+g("phin")+.4;sphi=std::sqrt(phi);vbi=Vtm*std::log(nsd*nd/(ni*ni));
    Xdep0=std::sqrt(2*es*phi/(q*nd*1e6));cdep0=std::sqrt(q*es*nd*1e6/2/phi);
    litl=std::sqrt(3*g("xj")*toxe);ldeb=std::sqrt(es*Vtm/(q*nd*1e6))/3;acdeT=g("acde")*std::pow(nd/2e16,-.25);
    vth0=(t?-1:1)*g("vth0");vfb=g("vfb");k1=g("k1");k2=g("k2");
    if(k2<0){double z=.5*k1/k2,b=.9*(phi-z*z);b=std::max(-30.,std::min(-3.,b));if(b>-29.999)throw std::runtime_error("vbsc");}
    tmpL=std::sqrt(es/epsox*toxe*Xdep0);
    theta0=th(g("dsub")*Leff/tmpL);thetaR=g("pdiblc1")*th(g("drout")*Leff/tmpL)+g("pdiblc2");
    vfbzb=vth0-g("dvt0")*th(g("dvt1")*Leff/tmpL)*(vbi-phi)-phi-k1*sphi;
    mstar=.5+std::atan(g("minv"))/M_PI;
    Rds=g("rdsw")*.5*(1+std::sqrt(1.01));cf=2*epsox/M_PI*std::log(1+.4e-6/toxe);
    vfbsd=Vtm*std::log(ng/nsd);vt2=std::max(0.,4*(vth0-vfb-phi));if(t)vt2=0;
    polyK=1e6*q*es*ng/(coxe*coxe);
    Isd=AD*g("jsd")+PDx*g("jswd")+W*g("jswgd");Iss=AS*g("jss")+PSx*g("jsws")+W*g("jswgs");
#define L_(n) n=g(#n);
    L_(nfactor)L_(dvt1)L_(dvt2)L_(dvtp0)L_(dvtp1)L_(voff)L_(voffcv)L_(eta0)L_(xj)L_(keta)L_(ags)L_(ua)L_(ub)L_(u0)L_(vsat)L_(pclm)L_(pdiblcb)L_(pvag)L_(delta)L_(pscbe1)L_(pscbe2)L_(fprout)L_(pdits)L_(pditsd)L_(pditsl)
    L_(alpha0)L_(alpha1)L_(beta0)L_(agidl)L_(bgidl)L_(cgidl)L_(egidl)L_(aigc)L_(bigc)L_(cigc)L_(aigsd)L_(bigsd)L_(cigsd)L_(cgdo)L_(cgso)L_(cgdl)L_(cgsl)L_(moin)L_(cgbo)
    ckd=g("ckappad");cks=g("ckappas");
    cj[0][0]=AD*g("cjd");cj[0][1]=PDx*g("cjswd");cj[0][2]=W*g("cjswgd");
    cj[1][0]=AS*g("cjs");cj[1][1]=PSx*g("cjsws");cj[1][2]=W*g("cjswgs");mjsw=g("mjswd");
    aa=g("aigbacc");ba=g("bigbacc");ca=g("cigbacc");na=g("nigbacc");ai=g("aigbinv");bi=g("bigbinv");ci=g("cigbinv");nin=g("nigbinv");ei=g("eigbinv");
    cvfac=1+std::pow(1e-7/Leff,.6);
  }
  D junction(const D&v,const double*c)const{ // v = reverse bias; charge on the diffusion side
    double b=c[0],s=c[1]+c[2];
    if(v.v>=0){D a=D(1)+v;return D(2*b)*(sqrt(a)-D(1))+D(s/(1-mjsw))*(powd(a,1-mjsw)-D(1));}
    return v*(D(b+s)-D(.5)*v*D(b*.5+s*mjsw));
  }
  D deplete(const D&vgs)const{ double v0=vfb+phi; if(vgs.v<=v0)return vgs;
    D t8=vgs-D(v0),t4=sqrt(D(1)+D(2/polyK)*t8),t2=D(2)*t8/(t4+D(1)),t3=D(.5/polyK)*t2*t2;
    D t7=D(1.12-.05)-t3,t6=sqrt(t7*t7+D(.224)),t5=D(1.12)-D(.5)*(t7+t6);return vgs-t5;}
  Out raw(D vd,D vg,D vs)const{ // polarity-normalised, relative to body
    bool rev=vd.v<vs.v; D lo=rev?vd:vs,hi=rev?vs:vd;
    D vds=hi-lo,vbs=-lo,vgs=vg-lo;
    double es=1.03594e-10;
    // effective body bias
    double vbsc=-30;D t0=vbs-D(vbsc+.001),t1=sqrt(t0*t0-D(.004*vbsc));
    D vb=t0.v>=0?D(vbsc)+D(.5)*(t0+t1):D(vbsc)*(D(1)-D(.002)/(t1-t0));
    double t9=.95*phi;t0=D(t9-.001)-vb;t1=sqrt(t0*t0+D(.004*t9));vb=D(t9)-D(.5)*(t0+t1);
    D sp=sqrt(D(phi)-vb),Xd=D(Xdep0/sphi)*sp;
    D lt1=D(std::sqrt(es/(coxe)))*sqrt(Xd)*(D(1)+D(dvt2)*vb);
    D e=exp(D(dvt1*Leff)/lt1),em=e-D(1),Th=e/(em*em+D(2*XMIN)*e);
    D dVt=Th*D(vbi-phi);
    D n=D(1)+D(nfactor*es/coxe)/Xd; D nVt=n*D(Vtm);
    D Vth=D(vth0-k1*sphi)+D(k1)*sp-D(k2)*vb-dVt-D(eta0*theta0)*vds
        -nVt*log(D(Leff)/(D(Leff)+D(dvtp0)*(D(1)+exp(D(-dvtp1)*vds))));
    D vge=deplete(vgs),vgst=vge-Vth;
    auto steff=[&](double ms,double vo){D x=D(ms)*vgst/nVt;D t10=nVt*softplus(x);
      D y=(D(vo)-D(1-ms)*vgst)/nVt;return t10/(D(ms)+n*D(coxe/cdep0)*cexp(y));};
    D V=steff(mstar,voff),Vc=steff(.5,voffcv);
    D geo=D(Leff)/(D(Leff)+D(2)*sqrt(D(xj)*Xd)),h1=D(.5*k1)/sp+D(k2);
    D Ab0=D(1)+h1*geo,kt=D(1)/(D(1)+D(keta)*vb);
    D Ab=(Ab0-h1*D(ags)*geo*geo*geo*V)*kt;D AbCV=Ab0*kt*D(cvfac);
    // mobility
    D f=(V+D(2)*Vth)/D(toxe),mu=D(u0)/(D(1)+f*(D(ua)+D(ub)*f));
    double WVR=Weff*vsat*coxe*Rds;D Es=D(2*vsat)/mu,EsL=Es*D(Leff),V2=V+D(2*Vtm);
    D a=D(2)*Ab*(Ab*D(WVR)),b=V2+Ab*EsL+D(3*WVR)*Ab*V2,c=V2*EsL+D(2*WVR)*V2*V2;
    D Vsat=D(2)*c/(b+sqrt(b*b-D(2)*a*c));
    D x1=Vsat-vds-D(delta),x2=sqrt(x1*x1+D(4*delta)*Vsat);
    D Vde=x1.v>=0?Vsat-D(.5)*(x1+x2):Vsat*(D(1)-D(2*delta)/(x2-x1));
    D dif=vds-Vde; if(dif.v<0)dif.v=0;
    D tm4=D(1)-D(.5)*Ab*Vsat/V2,Vas=(EsL+Vsat+D(2*WVR)*V*tm4)/(D(1)+D(WVR)*Ab);
    auto cox=[&](const D&x,double shift,double t){D tc=D(1.9e-9)/(D(1)+powd((x+D(shift))/D(2e8*t),.7));return D(es*coxp)/(D(es)+D(coxp)*tc);};
    D beta=mu*cox(V,vt2,toxp)*D(Weff/Leff);
    D gche=beta*V*(D(1)-D(.5)*Vde*Ab/V2)/(D(1)+Vde/EsL),Idl=gche/(D(1)+gche*D(Rds));
    D FP=D(1)/(D(1)+D(fprout*std::sqrt(Leff))/V2),Pv=D(1)+D(pvag)*V/EsL;
    D Va=Vas,Cclm(XMAX);
    if(dif.v>1e-10){Cclm=FP*Pv*(D(1)+D(Rds)*Idl)*(D(Leff)+Vsat/Es)/D(pclm*litl);Va=Vas+Cclm*dif;}
    D t8=Ab*Vsat,VDI=(V2-V2*t8/(V2+t8))/D(thetaR)/(D(1)+D(pdiblcb)*vb)*Pv;
    D VDT=(D(1)+D(1+pditsl*Leff)*cexp(D(pditsd)*vds))/D(pdits)*FP;
    D Ia=Idl*(D(1)+dif/VDI)*(D(1)+dif/VDT)*(D(1)+log(Va/Vas)/Cclm);
    D VAS=dif.v>pscbe1*litl/XT?D(Leff/pscbe2)*exp(D(pscbe1*litl)/dif):D(XMAX*Leff/pscbe2);
    double at=(alpha0+alpha1*Leff)/Leff;
    D Isub=(dif.v>beta0/XT?D(at)*dif*exp(D(-beta0)/dif):D(at*XMIN)*dif)*Ia*Vde;
    D Ids=Ia*(D(1)+dif/VAS)*Vde;
    // gate induced leakage at both physical ends
    auto gidl=[&](const D&vxy,const D&vgx,const D&vdb){D F=(vxy-deplete(vgx)-D(egidl))/D(3*toxe);if(F.v<=0||vdb.v<=0)return D(0);
      D z=D(bgidl)/F;D I=D(agidl*W)*F*(z.v<100?exp(-z):D(3.720075976e-44));D c3=vdb*vdb*vdb;return I*c3/(D(cgidl)+c3);};
    D vdsP=vd-vs;
    D Igd_l=gidl(vdsP,vg-vs,vd),Igs_l=gidl(-vdsP,vg-vd,vs);
    // accumulation potential
    D v3=D(vfbzb-.02)-vge+vb,tq=sqrt(v3*v3-D(.08*vfbzb)),Vfe=D(vfbzb)-D(.5)*(v3+tq);D Vac=D(vfbzb)-Vfe;if(Vac.v<0)Vac=D(0);
    double hk=.5*k1;
    auto bulkv=[&](const D&vx){D t3=vge-Vfe-vb-vx;return t3.v<=0?t3*D(1):D(k1)*(sqrt(D(hk*hk)+t3)-D(hk));};
    D Vox=bulkv(V)+V;
    double A0=type?3.42537e-7:4.97232e-7,B0=type?1.16645e12:7.45669e11;
    D aux=D(Vtm)*softplus((vge-D(vth0))/D(Vtm));
    D Igc=D(A0*Weff*Leff/(toxe*toxe))*vge*aux*cexp(D(-B0*toxe)*(D(aigc)-D(bigc)*Vox)*(D(1)+D(cigc)*Vox));
    D pe=exp(-Vde),den=Vde*Vde+D(2e-4);
    D IgcS=Igc*(Vde+pe-D(1)+D(1e-4))/den,IgcD=Igc*(D(1)-(Vde+D(1))*pe+D(1e-4))/den;
    auto edge=[&](const D&v){D ve=sqrt((v-D(vfbsd))*(v-D(vfbsd))+D(1e-4));return D(A0*Weff*lint/(toxe*toxe))*v*ve*cexp(D(-B0*toxe)*(D(aigsd)-D(bigsd)*ve)*(D(1)+D(cigsd)*ve));};
    D Ied=edge(vg-vd),Iesr=edge(vg-vs);
    D v1=D(Vtm*na)*softplus((D(vfbzb)+vb-vge)/D(Vtm*na));
    D v5=D(Vtm*nin)*softplus((Vox-D(ei))/D(Vtm*nin));
    double Bb=-7.45669e11*toxe,Ab_=4.97232e-7*Weff*Leff/(toxe*toxe);
    D Igb=D(Ab_)*(vge-vb)*(v1*cexp(D(Bb)*(D(aa)-D(ba)*Vac)*(D(1)+D(ca)*Vac))+D(.75610)*v5*cexp(D(Bb*1.31724)*(D(ai)-D(bi)*Vox)*(D(1)+D(ci)*Vox)));
    D jd=D(Isd)*(D(1)-cexp(D(-1/Vtm)*vd)),js=D(Iss)*(D(1)-cexp(D(-1/Vtm)*vs)); // into the diffusion
    Out o;D igD=rev?IgcS:IgcD,igS=rev?IgcD:IgcS;
    D ch=rev?-Ids:Ids;
    o.id=ch+(rev?D(0):Isub)+Igd_l+jd-igD-Ied;
    o.is=-ch+(rev?Isub:D(0))+Igs_l+js-igS-Iesr;
    o.ig=igD+igS+Ied+Iesr+Igb;
    o.ib=-(o.id+o.is+o.ig);
    // charges
    double WL=Weff*Leff;D CoxI=cox(Vc,vt2,toxp);
    D tcn=D(ldeb)*cexp(D(acdeT/(1e8*toxp))*(vge-vb-D(vfbzb)));double lk=1e-3*toxp;
    D w3=D(ldeb-lk)-tcn;tcn=D(ldeb)-D(.5)*(w3+sqrt(w3*w3+D(4*lk*ldeb)));
    D CoxA=D(WL)*D(es*coxp)/(D(es)+D(coxp)*tcn);
    D Qac=CoxA*(Vfe-D(vfbzb)),Qsb=CoxA*bulkv(Vc);
    D dp=D(Vtm)*log(D(1)+(D(2*k1*sphi)+Vc)*Vc/D(moin*Vtm*k1*k1));
    D q0=Vc-dp-D(.001),Vg_=D(.5)*(q0+sqrt(q0*q0+D(.004)*Vc));
    if(q0.v<0)Vg_=D(.002)*Vc/(sqrt(q0*q0+D(.004)*Vc)-q0);
    D Vs2=Vg_/AbCV,y4=Vs2-vds-D(.02),y0=sqrt(y4*y4+D(.08)*Vs2);
    D Vc_=y4.v>=0?Vs2-D(.5)*(y4+y0):Vs2*(D(1)-D(.04)/(y0-y4));
    D C=D(WL)*CoxI,z0=AbCV*Vc_,z1=Vg_-D(.5)*z0,z3=z0*Vc_/(D(12)*z1);
    D qg_=C*(Vg_-D(.5)*Vc_+z3),qb_=C*(D(1)-AbCV)*(D(.5)*Vc_-z3);
    D qsrc=-(D(.5)*C/(z1*z1))*(Vg_*(D(2./3)*z0*z0+Vg_*(Vg_-D(4./3)*z0))-D(2./15)*z0*z0*z0);
    D qdrn=-(qg_+qb_+qsrc);
    qg_=qg_+Qac+Qsb;qb_=qb_-Qac-Qsb;
    auto ov=[&](const D&v,double c0,double cl,double ck){D s=v+D(.02),r=D(.5)*(s-sqrt(s*s+D(.08)));D r4=sqrt(D(1)-D(4/ck)*r);
      return D(Weff*(c0+cf+cl))*v-D(Weff*cl)*(r+D(.5*ck)*(r4-D(1)));};
    D od=ov(vg-vd,cgdo,cgdl,ckd),os=ov(vg-vs,cgso,cgsl,cks);
    D Jd=junction(vd,cj[0]),Js=junction(vs,cj[1]);
    o.qd=(rev?qsrc:qdrn)-od+Jd;o.qs=(rev?qdrn:qsrc)-os+Js;
    o.qg=qg_+od+os+D(cgbo*Leff)*vg;
    o.qb=-(o.qd+o.qs+o.qg);
    for(D*p:{&o.qd,&o.qs,&o.qg,&o.qb}){p->v*=1e15;for(double&x:p->d)x*=1e15;}
    for(D*p:{&o.id,&o.is,&o.ig,&o.ib}){p->v*=1e3;for(double&x:p->d)x*=1e3;}
    return o;
  }
  // physical terminal voltages; body at vb. derivative order d,g,s physical
  Out eval(double vd,double vg,double vs,double vb)const{
    double s=type?-1:1;D a(s*(vd-vb)),b(s*(vg-vb)),c(s*(vs-vb));a.d[0]=1;b.d[1]=1;c.d[2]=1;
    Out o=raw(a,b,c);
    if(type)for(D*p:{&o.qd,&o.qg,&o.qs,&o.qb,&o.id,&o.ig,&o.is,&o.ib})p->v=-p->v; // derivs: (-)(-)=+
    return o;
  }
};
