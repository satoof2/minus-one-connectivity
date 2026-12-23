from fractions import Fraction as F
from math import comb, log2
import random,time,json,platform
from pathlib import Path
class Bits:
 def __init__(self,seed): self.r=random.Random(seed); self.n=0
 def bit(self): self.n+=1; return self.r.getrandbits(1)
def choice(b,weights):
 a=p=0; total=sum(weights)
 while True:
  a=2*a+b.bit(); p+=1; lo=F(a,1<<p); hi=F(a+1,1<<p); start=0
  for i,w in enumerate(weights):
   end=start+w
   if lo>=F(start,total) and hi<=F(end,total): return i
   start=end
class HG:
 def __init__(self,N,r,c):
  assert N>=1 and 0<=r<=N and 0<=c<=N
  self.N,self.r,self.c=N,r,c
  self.lo=max(0,r+c-N); self.hi=min(r,c)
  self.m=min(self.hi,max(self.lo,(r+1)*(c+1)//(N+2)))
  var=F(r*c*(N-r)*(N-c),N*N*(N-1)) if N>1 else F(0)
  self.u=1
  while self.u*self.u<256*max(1,var): self.u*=2
  self.t=self.u.bit_length()-1; self.trials=0
 def ratio(self,x):
  if not self.lo<=x<=self.hi: return F(0)
  N,r,c=self.N,self.r,self.c; q=F(1)
  for y in range(self.m,x): q*=F((c-y)*(r-y),(y+1)*(N-c-r+y+1))
  for y in range(x,self.m): q*=F((y+1)*(N-c-r+y+1),(c-y)*(r-y))
  return q
 def sample(self,b,eager=False):
  if self.lo==self.hi: return self.lo
  while True:
   self.trials+=1; side=choice(b,[1,2*self.u,2*self.u])
   if side==0: return self.m
   sign=1 if side==1 else -1; k=0
   while b.bit(): k+=1
   a=h=v=p=0
   if eager:
    for _ in range(self.t): a=2*a+b.bit()
    h=self.t
   while True:
    if h<self.t: a=2*a+b.bit(); h+=1
    v=2*v+b.bit(); p+=1
    d0=k*self.u+(a<<(self.t-h))+1
    d1=k*self.u+((a+1)<<(self.t-h))
    lower=(1<<k)*self.ratio(self.m+sign*d1)
    upper=(1<<k)*self.ratio(self.m+sign*d0)
    assert 0<=lower<=upper<=1
    if F(v+1,1<<p)<=lower:
     while h<self.t: a=2*a+b.bit(); h+=1
     return self.m+sign*(k*self.u+a+1)
    if F(v,1<<p)>=upper: break
def ref(N,r,c):
 return {x:F(comb(c,x)*comb(N-c,r-x),comb(N,r)) for x in range(max(0,r+c-N),min(r,c)+1)}
def main():
 checks=0
 for N in range(1,18):
  for r in range(N+1):
   for c in range(N+1):
    s=HG(N,r,c); pm=ref(N,r,c)
    for x,p in pm.items():
     assert s.ratio(x)==p/pm[s.m]
     if x!=s.m: assert (1<<((abs(x-s.m)-1)//s.u))*s.ratio(x)<=1
     checks+=1
 rows=[]
 for N,r,c in [(16,8,8),(256,128,128),(4096,2048,2048),(4096,64,64),(65536,256,256),(2**32,8,2**31),(2**64,1,1),(16,0,8)]:
  pm=ref(N,r,c) if min(r,c)<=256 else None
  H=-sum(float(p)*log2(float(p)) for p in pm.values() if float(p)>0) if pm else None
  for eager in [False,True]:
   start=time.perf_counter(); s=HG(N,r,c); prep=time.perf_counter()-start
   b=Bits(20261223); n=100; hist={}; start=time.perf_counter()
   for _ in range(n):
    x=s.sample(b,eager); hist[x]=hist.get(x,0)+1
   elapsed=time.perf_counter()-start
   tv=sum(abs(hist.get(x,0)/n-float(p)) for x,p in pm.items())/2 if pm else None
   rows.append(dict(N=N,r=r,c=c,L=sum(x.bit_length() for x in [N,r,c]),H=H,eager=eager,n=n,bits=b.n/n,seconds=elapsed,prep_seconds=prep,trials=s.trials/n,empirical_tv=tv,hist=hist))
 out=dict(seed=20261223,python=platform.python_version(),platform=platform.platform(),exact_checks=checks,rows=rows)
 Path(__file__).with_name('results.json').write_text(json.dumps(out,indent=2))
 print(json.dumps({**out,'rows':[{k:v for k,v in row.items() if k!='hist'} for row in rows]},indent=2))
if __name__=='__main__': main()
