from fractions import Fraction as F
from math import factorial as fac
import json
from pathlib import Path

def run(layers,T,z):
    ps=[]
    for n,r,c,w in layers:
        a={t:F(w*z)**t/F(fac(t)*fac(r-t)*fac(c-t)*fac(n-r-c+t)) for t in range(max(0,r+c-n),min(r,c)+1)}
        s=sum(a.values()); ps.append({t:v/s for t,v in a.items()})
    widths=[1/max(p.values()) for p in ps]
    j=max(range(3),key=lambda k:widths[k]); i,h=[k for k in range(3) if k!=j]
    mass=sum(a*b*ps[j].get(T-x-y,0) for x,a in ps[i].items() for y,b in ps[h].items())
    alpha=mass/max(ps[j].values())
    # Independently enumerate the original, untilted conditional weights.
    raw={}
    for x in ps[0]:
        for y in ps[1]:
            ts=(x,y,T-x-y)
            if ts[2] not in ps[2]:continue
            v=F(1)
            for (n,r,c,w),t in zip(layers,ts):
                v*=F(w)**t/F(fac(t)*fac(r-t)*fac(c-t)*fac(n-r-c+t))
            raw[ts]=v
    Z=sum(raw.values())
    for ts,v in raw.items():
        assert v/Z==ps[0][ts[0]]*ps[1][ts[1]]*ps[2][ts[2]]/mass
    return dict(layers=[[n,r,c,str(w)] for n,r,c,w in layers],T=T,z=str(z),widths=list(map(str,widths)),last=j,alpha=str(alpha),decimal=float(alpha),support=len(raw),mean=str(sum(sum(t*p for t,p in a.items()) for a in ps)))
cases=[([(20,2,15,F(1,7)),(30,17,4,F(9,2)),(40,21,19,F(2,3))],t,z) for t,z in [(12,F(1)),(12,F(1,8)),(3,F(1)),(3,F(1,100))]]
cases += [([(4*a,2*a,2*a,F(1)) for a in (16,16,1)],33,F(1)), ([(20,2,3,F(1)),(30,4,5,F(1)),(40,6,7,F(1))],0,F(1))]
Path(__file__).with_name('results.json').write_text(json.dumps([run(*c) for c in cases],ensure_ascii=False,indent=2)+'\n')
print('6 exact rational cases passed')
