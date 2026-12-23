from fractions import Fraction as F
from math import factorial, lcm
from pathlib import Path
import json, random
ROOT=Path(__file__).resolve().parents[2]
D=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def det(u,v): return u[0]*v[1]-u[1]*v[0]
def uniform(n,rng):
    while True:
        a=rng.getrandbits((n-1).bit_length())
        if a<n:return a
def coin(p,rng): return uniform(p.denominator,rng)<p.numerator
def choose(ws,rng):
    den=lcm(*(x.denominator for x in ws)); ns=[int(x*den) for x in ws]
    a=uniform(sum(ns),rng)
    for i,n in enumerate(ns):
        if a<n:return i
        a-=n
class Cone:
    def __init__(self,layers,T):
        self.layers=layers; self.T=T
        self.intervals=[range(max(0,r+c-n),min(r,c)+1) for n,r,c,w in layers]
        self.raw={(a,b):self.q((a,b)) for a in self.intervals[0] for b in self.intervals[1] if T-a-b in self.intervals[2]}
        if not self.raw:raise ValueError('empty fiber')
        self.top=max(self.raw.values()); self.modes=sorted(p for p,q in self.raw.items() if q==self.top)
        self.y=self.modes[0]; self.ns=[]
        for u in D:
            k=1
            while self.r((k*u[0],k*u[1]))>F(1,2):k+=1
            self.ns.append(k)
        self.ws=[F(4*self.ns[i]*self.ns[(i+1)%6]) for i in range(6)]
        self.W=sum(self.ws); self.Z=sum(self.raw.values())/self.top
    def q(self,p):
        ts=(*p,self.T-sum(p)); out=F(1)
        for t,(n,r,c,w) in zip(ts,self.layers):
            cells=(t,r-t,c-t,n-r-c+t)
            if min(cells)<0:return F(0)
            out*=F(w)**t
            for x in cells:out/=factorial(x)
        return out
    def r(self,z): return self.q((self.y[0]+z[0],self.y[1]+z[1]))/self.top
    def envelope(self,z):
        e=F(0)
        for i,u in enumerate(D):
            v=D[(i+1)%6]; assert det(u,v)==1
            k,l=det(z,v),det(u,z)
            if min(k,l)>=0:e+=F(1,2**(k//self.ns[i]+l//self.ns[(i+1)%6]))
        return e
    def sample(self,rng):
        while True:
            j=choose(self.ws,rng); coords=[]
            for i in (j,(j+1)%6):
                t=0
                while rng.getrandbits(1):t+=1
                coords.append(self.ns[i]*t+uniform(self.ns[i],rng))
            z=tuple(coords[0]*D[j][a]+coords[1]*D[(j+1)%6][a] for a in (0,1))
            if coin(self.r(z)/self.envelope(z),rng):
                a,b=self.y[0]+z[0],self.y[1]+z[1]
                return (a,b,self.T-a-b)
def run(case):
    layers=[(n,r,c,F(w)) for n,r,c,w in case['layers']]; T=case['T']; z=F(case['z'])
    obj=Cone(layers,T); ps=[]
    for (n,r,c,w),interval in zip(layers,obj.intervals):
        p={t:(w*z)**t/F(factorial(t)*factorial(r-t)*factorial(c-t)*factorial(n-r-c+t)) for t in interval}
        s=sum(p.values());ps.append({t:q/s for t,q in p.items()})
    j=min(range(3),key=lambda i:max(ps[i].values())); M=max(ps[j].values())
    total=sum(ps[0][a]*ps[1][b]*ps[2][T-a-b] for a,b in obj.raw)
    accepted=F(0); rows=[]
    for p,q in obj.raw.items():
        delta=tuple(p[i]-obj.y[i] for i in (0,1)); R=q/obj.top; E=obj.envelope(delta)
        assert E>=R
        mass=(E/obj.W)*(R/E); accepted+=mass
        target=q/sum(obj.raw.values())
        assert mass/(obj.Z/obj.W)==target==ps[0][p[0]]*ps[1][p[1]]*ps[2][T-sum(p)]/total
        rows.append(dict(t=[*p,T-sum(p)],target=str(target),envelope=str(E),accepted=str(mass)))
    assert accepted==obj.Z/obj.W>=F(1,192)
    residual=total/M
    if 'alpha' in case:assert residual==F(case['alpha'])
    rng=random.Random(9009)
    for _ in range(50):assert obj.sample(rng)[:2] in obj.raw
    return dict(layers=case['layers'],T=T,z=str(z),support=len(rows),modes=obj.modes,widths=obj.ns,W=str(obj.W),Z=str(obj.Z),cone=str(accepted),cone_decimal=float(accepted),residual=str(residual),residual_decimal=float(residual),points=rows)
if __name__=='__main__':
    cases=json.loads((ROOT/'rank-two-sections10/09-assets/results.json').read_text())
    cases += [dict(layers=[[4,2,2,'1']]*3,T=3,z='1'),dict(layers=[[2,1,1,'1']]*3,T=1,z='1'),dict(layers=[[0,0,0,'1'],[8,4,4,'1'],[8,4,4,'1']],T=4,z='1')]
    out=[run(c) for c in cases]
    Path(__file__).with_name('results.json').write_text(json.dumps(out,ensure_ascii=False,indent=2)+'\n')
    for i,r in enumerate(out,1):print(i,r['support'],len(r['modes']),r['widths'],r['cone_decimal'],r['residual_decimal'])
    print('All 9 full-support rational checks and 450 sampler smoke checks passed')
