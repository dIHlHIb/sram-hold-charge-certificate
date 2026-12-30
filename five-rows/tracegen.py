"""Point specialization of the pinned interval law, for search only."""
from pathlib import Path
import sys
root=Path(sys.argv[1])
def read(p):return (root/p).read_text()
def change(s,begin,end,repl):
    a=s.index(begin)
    return s[:a]+repl+s[s.index(end,a):]
s=read("device.h")
s=change(s,'#include "clip.h"','// Quantities',r"""
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <stdexcept>
using namespace std;
using B=double;
void require(bool ok,const char* msg){if(!ok)throw runtime_error(msg);}
double sq(double x){return x*x;}
double cube(double x){return x*x*x;}
double inv(double x){return 1/x;}
double dec(double x){return x;}
double ex(double x){return exp(x);}
double ln(double x){return log(x);}
double root(double x){return sqrt(x);}
double power(double x,double y){return pow(x,y);}
double positive(double x){return max(0.,x);}
double pos(double x){return positive(x);}
double clipExp(double x){return x< -34?1.713908431e-15:x>34?5.834617425e14:exp(x);}
double un(double,double v,double,double){return v;}
double tight(double v){return v;}
struct Four {array<double,4> q; double core; array<double,4> rest;
 double I(int i)const{return rest[i]+(i==0?core:i==2?-core:0);}
};
""")
s=change(s,'inline B atanSmall','template<class T> T theta','inline B atanSmall(double x){return atan(x);}\n')
s=s.replace('range(z).mag()', 'abs(z)').replace('range(z).hi','z').replace('shift).lo','shift)').replace('flat.hi','flat')
t=read('law.hpp')
t=change(t,'#pragma once','    const B h=',r"""
static const Device card[2]={Device(true),Device(false)};
inline Four at(int pol, double Dn, double Gn, double Sn){
    const auto &c=card[pol];
    using T=double;
    bool rev=Dn<Sn;
    T x=Dn-Sn, gate=Gn-Sn;
""")
t=change(t,'    require(rev?', '    T g=tight','')
t=change(t,'    B det=root', '    T z=','')
t=change(t,'    // Express', '    T area=', '    T drain=unit-source;\n')
t=change(t,'            if(v.hi','    T jd=', '            return v<=0?low(v):high(v);\n        };return value(y);\n    };\n')
t=change(t,'    if(diff.v.lo', '    T dibl=', '    if(diff<=1e-10) clfix=ln(1+large/va)/large-cl;\n')
t=change(t,'        if(diff.v.hi', '    B idfix=', '        return diff<arg/34?floor:ex(-arg/diff);\n    };\n')
for x in ['num','snum']:
    t=t.replace('meet('+x+',.5*dd2*hull(ed,B(1)))',x)
t=change(t,'        return arg.hi','    B ba=', '        return arg>34?val:r;\n    };\n')
t=change(t,'        if(fieldG.hi>=', '        B z=cube', '        if(fieldG>=cut)factor=ex(-c.bgidl/fieldG);\n')
t=change(t,'        B mult=hull','        return c.width', '        B mult=z/(cc+z);\n')
t=change(t,'    for(int j:{0,2})','    B di=', '')
t=t.split('// Box helpers')[0].replace('range(','(').replace('.lo','').replace('.hi','')
import re
t=re.sub(r'\.(v|c)\b','',t)
Path('point.hpp').write_text(s+t)
