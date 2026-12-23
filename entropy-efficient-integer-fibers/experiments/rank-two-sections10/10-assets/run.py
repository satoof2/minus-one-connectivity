from fractions import Fraction as F
from math import comb
from bisect import bisect_right
from pathlib import Path
import importlib.util,random,time,json,platform,sys
sys.dont_write_bytecode=True
src=Path(__file__).resolve().parents[2]/'toric-arbitrary10/10-assets/run.py'
spec=importlib.util.spec_from_file_location('baseline',src); old=importlib.util.module_from_spec(spec); spec.loader.exec_module(old)
class Sampler(old.HG):
 def __init__(self,N,r,c,s):
  super().__init__(N,r,c); self.v=1
  a=min(self.m,r-self.m,c-self.m,N-r-c+self.m)
  while self.v**2<256*(a+1): self.v*=2
  self.u=max(2,self.v>>s); self.K=16; self.P=24; self.parts=[(0,0,1,F(1))]
  if self.lo==self.hi:
   self.weights=[1]; self.cum=[1]; self.total=1; return
  for sign in [-1,1]:
   for d in range(1,self.K*self.v+1,self.u):
    f=self.ratio(self.m+sign*d)
    h=F((f.numerator*(1<<self.P)+f.denominator-1)//f.denominator,1<<self.P)
    if h: self.parts.append((sign,d,self.u,h))
   self.parts.append((sign,None,self.v,F(1,1<<self.K)))
  masses=[(2*self.v*h if d is None else w*h) for sign,d,w,h in self.parts]
  self.weights=[int(x*(1<<self.P)) for x in masses]; self.cum=[]; total=0
  for w in self.weights: total+=w; self.cum.append(total)
  self.total=total
 def choose(self,b):
  a=p=0
  while True:
   a=2*a+b.bit(); p+=1; den=1<<p
   i=bisect_right(self.cum,(a*self.total)//den)
   if (a+1)*self.total<=self.cum[i]*den: return self.parts[i]
 def sample(self,b):
  if self.lo==self.hi: return self.m
  while True:
   self.trials+=1; sign,d,w,height=self.choose(b)
   if sign==0: return self.m
   if d is None:
    k=self.K
    while b.bit(): k+=1
    d=k*self.v+1; height=F(1,1<<k)
   t=w.bit_length()-1; a=h=z=p=0
   while True:
    if h<t: a=2*a+b.bit(); h+=1
    z=2*z+b.bit(); p+=1
    near=d+(a<<(t-h)); far=d+((a+1)<<(t-h))-1
    low=self.ratio(self.m+sign*far)/height; high=self.ratio(self.m+sign*near)/height
    assert 0<=low<=high<=1
    if F(z+1,1<<p)<=low:
     while h<t: a=2*a+b.bit(); h+=1
     return self.m+sign*(d+a)
    if F(z,1<<p)>=high: break

def main():
 rows=[]; checks=0
 cases=[(16,8,8),(256,128,128),(4096,2048,2048),(4096,64,64),(2**32,8,2**31),(2**64,1,1),(10,5,5),(16,0,8)]
 for N,r,c in cases:
  for s in [0,3,6,9]:
   start=time.perf_counter(); obj=Sampler(N,r,c,s); prep=time.perf_counter()-start
   # Independent point checks, never enumerate the support.
   if N<=4096:
    for x in set([obj.lo,obj.hi,obj.m,(obj.lo+obj.m)//2,(obj.hi+obj.m)//2]):
     assert obj.ratio(x)==F(comb(c,x)*comb(N-c,r-x),comb(c,obj.m)*comb(N-c,r-obj.m)); checks+=1
   b=old.Bits(20261223); n=300; hist={}; start=time.perf_counter()
   for _ in range(n):
    x=obj.sample(b); assert obj.lo<=x<=obj.hi; hist[x]=hist.get(x,0)+1
   elapsed=time.perf_counter()-start
   rows.append(dict(N=N,r=r,c=c,L=sum(max(1,x.bit_length()) for x in [N,r,c]),s=s,v=obj.v,u=obj.u,rectangles=sum(d is not None for _,d,_,_ in obj.parts),potential_rectangles=1+2*obj.K*obj.v//obj.u,prep_ms=prep*1000,iteration_us=elapsed/max(1,obj.trials)*1e6,sample_ms=elapsed/n*1000,acceptance=n/obj.trials if obj.trials else 1,bits=b.n/n,trials=obj.trials,n=n,hist=hist))
 out=dict(seed=20261223,python=platform.python_version(),platform=platform.platform(),point_checks=checks,rows=rows)
 Path(__file__).with_name('results.json').write_text(json.dumps(out,indent=2)); print('completed',len(rows),'rows',checks,'point checks')
if __name__=='__main__': main()
