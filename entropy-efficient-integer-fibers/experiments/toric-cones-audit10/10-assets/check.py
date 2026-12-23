from fractions import Fraction as F
from itertools import product, combinations
from math import factorial, comb, prod
from pathlib import Path
import json

def paths(p,q,i=0,j=0):
    if (i,j)==(p-1,q-1): yield [(i,j)]; return
    if i+1<p:
        for t in paths(p,q,i+1,j): yield [(i,j)]+t
    if j+1<q:
        for t in paths(p,q,i,j+1): yield [(i,j)]+t
cones=[]
for mask in range(1,15):
    P=[i for i in range(4) if mask>>i&1]; N=[i for i in range(4) if not mask>>i&1]
    for path in paths(len(P),len(N)): cones.append([(P[i],N[j]) for i,j in path])
assert len(cones)==20

def coords(edges,z):
    z=list(z); todo=list(enumerate(edges)); k=[0]*3
    while todo:
        deg=[sum(v in e for _,e in todo) for v in range(4)]
        v=deg.index(1)
        ix,(a,b)=next((ix,e) for ix,e in todo if v in e)
        k[ix]=z[v] if v==a else -z[v]
        z[a]-=k[ix]; z[b]+=k[ix]; todo.remove((ix,(a,b)))
    assert not any(z)
    return k

def run(name,layers,T):
    def cells(t): return [(v,r-v,c-v,n-r-c+v) for v,(n,r,c,w) in zip(t,layers)]
    def q(t):
        cs=cells(t)
        if any(min(c)<0 for c in cs):return F(0)
        return prod(F(w)**v/prod(factorial(a) for a in c) for v,c,(_,_,_,w) in zip(t,cs,layers))
    ranges=[range(max(0,r+c-n),min(r,c)+1) for n,r,c,w in layers]
    raw={t:q(t) for t in product(*ranges) if sum(t)==T}
    top=max(raw.values()); modes=[t for t,v in raw.items() if v==top]; y=min(modes)
    widths={}; data={}
    for a,b in set(e for C in cones for e in C):
        t=list(y);t[a]+=1;t[b]-=1;rho=q(t)/top
        m=min(v+1 for i in (a,b) for v in cells(y)[i]); h=1<<((m.bit_length()-1)//2)
        V=max(F(1),1/(1-rho+F(1,h))); s=1
        while s<V:s*=2
        widths[a,b]=8*s
        data[str((a,b))]=dict(rho=str(rho),m=m,s=s,n=8*s)
    W=sum(8*prod(widths[e] for e in C) for C in cones)
    total=sum(raw.values()); accepted=F(0); uncorrected=F(0); rows=[]
    # Independent combinatorial weights differ by the layer constant prod(c! (n-c)!).
    alt={t:prod(F(w)**v*comb(c,v)*comb(n-c,r-v) for v,(n,r,c,w) in zip(t,layers)) for t in raw}
    norm=sum(alt.values())
    for t,qv in raw.items():
        z=[v-u for v,u in zip(t,y)]; labels=[]
        for j,C in enumerate(cones):
            k=coords(C,z)
            if min(k)>=0:
                E=F(1,2**sum(v//widths[e] for v,e in zip(k,C)))
                assert qv/top<=E
                labels.append((j,k,E))
        assert labels
        m=len(labels); mass=F(0); detail=[]
        for j,k,E in labels:
            f=qv/top/(m*E); assert 0<=f<=1
            mass+=E/F(W)*f
            detail.append(dict(label=j,k=k,E=str(E),accept=str(f)))
        accepted+=mass;uncorrected+=m*qv/top/W
        assert mass==qv/top/W
        assert qv/total==alt[t]/norm
        rows.append(dict(t=t,q=str(qv),target=str(alt[t]/norm),multiplicity=m,accepted=str(mass),labels=detail))
    assert accepted==total/top/W
    assert all(F(r['accepted'])/accepted==F(r['target']) for r in rows)
    return dict(name=name,layers=layers,T=T,support=len(raw),modes=modes,widths=data,W=W,alpha=str(accepted),alpha_decimal=float(accepted),uncorrected_alpha=str(uncorrected),points=rows)

cases=[('small',[(4,2,2,'1')]*4,4),('ties',[(2,1,1,'1')]*4,2),('biased',[(6,3,3,w) for w in ('1/100','1','7','100')],6),('face2',[(0,0,0,'1')]+[(4,2,2,'1')]*3,3),('face1',[(0,0,0,'1')]*2+[(8,4,4,'1')]*2,4),('singleton',[(4,2,2,'1')]*4,0),('wide',[(40,20,20,'1')]*4,40)]
if __name__=='__main__':
    out=[run(*c) for c in cases]
    Path(__file__).with_name('results.json').write_text(json.dumps(out,ensure_ascii=False,indent=2)+'\n')
    for x in out:print(x['name'],x['support'],len(x['modes']),x['alpha_decimal'])
