// Charge and current of one six-transistor cell with derivatives, from bsim.hpp.
#pragma once
#include "bsim.hpp"
#include <random>
#include <cstdio>
#include <cstring>
#include <array>
#include <memory>
using namespace std;
typedef vector<double> Gene;
static const double GAM=1-1/std::sqrt(2.0);
static double TOL=1e-7;static double V0=.9;static Mos*NM,*PM;
struct CellOut{double q[2],f[2],ql[2],il[2];double qv[2][4],fv[2][4],qlv[2][4],ilv[2][4];}; // vars: vh vl bh bl ; f = current INTO node, il = current drawn from line
static void cellEval(const double*x,double wl,const double*of,CellOut&o){ // of: n@H p@H acc@H n@L p@L acc@L
  memset(&o,0,sizeof o);
  for(int i=0;i<2;i++){o.q[i]=.2*x[i];o.qv[i][i]=.2;}
  for(int i=0;i<2;i++){int j=1-i;
    for(int p=0;p<2;p++){
      double s=p?V0:0;Out r=(p?PM:NM)->eval(x[i],x[j]+of[3*i+p],s,s);
      o.q[i]+=r.qd.v;o.qv[i][i]+=r.qd.d[0];o.qv[i][j]+=r.qd.d[1];
      o.q[j]+=r.qg.v;o.qv[j][i]+=r.qg.d[0];o.qv[j][j]+=r.qg.d[1];
      o.f[i]-=r.id.v;o.fv[i][i]-=r.id.d[0];o.fv[i][j]-=r.id.d[1];
      o.f[j]-=r.ig.v;o.fv[j][i]-=r.ig.d[0];o.fv[j][j]-=r.ig.d[1];
    }
    Out r=NM->eval(x[2+i],wl+of[3*i+2],x[i],0);
    o.q[i]+=r.qs.v;o.qv[i][i]+=r.qs.d[2];o.qv[i][2+i]+=r.qs.d[0];
    o.f[i]-=r.is.v;o.fv[i][i]-=r.is.d[2];o.fv[i][2+i]-=r.is.d[0];
    o.ql[i]=r.qd.v;o.qlv[i][i]=r.qd.d[2];o.qlv[i][2+i]=r.qd.d[0];
    o.il[i]=r.id.v;o.ilv[i][i]=r.id.d[2];o.ilv[i][2+i]=r.id.d[0];
  }
}
