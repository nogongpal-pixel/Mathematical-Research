"""Independently compare rational-factor and Ferrers-cell counts for all n<=N and t<=T."""
from collections import Counter
from itertools import combinations
from fractions import Fraction
from math import comb
N,T=52,12
def check(M,S):
 ok=[r for r in range(N+1) if r%M in S]
 P=Counter()
 counts=Counter()
 def walk(n,rows,imax):
  P[n]+=1
  colheight=Counter(j for v in rows for j in range(1,v+1))
  for i,v in enumerate(rows,1):
   for j in range(1,v+1): counts[n,v-j+colheight[j]-i+1]+=1
  for r in ok:
   if n+r>N or r>imax:break
   walk(n+r,rows+[r],r)
 walk(0,[],N)
 for t in range(1,T+1):
  R=Counter()
  c=Fraction()
  for s in S:
   for r in range(t):
    k=t-r
    j=(s-r-1)%M+1
    offsets=[d for d in range(r) if (j+d)%M in S]
    a=len(offsets)
    c+=Fraction(1,M*(k+a))
    def terms(p,left,weight):
     if p<a:
      for h in range(left):terms(p+1,left-h,weight+(j+offsets[p])*h)
      return
     base=weight+(j+r)*left
     for u in range(a+1):
      for B in combinations(offsets,u):
       for e in range(base+u*j+sum(B),N+1,M*(k+u)):R[e]+=(-1)**u
    terms(0,k,0)
  for n in range(N+1):
   value=sum(co*P[n-e] for e,co in R.items() if e<=n)
   assert value==counts[n,t],(M,n,t,value,counts[n,t])
  print(M,t,c,float(c))
  if t>=3: assert c >= (Fraction(1,2) if M==5 else Fraction(9,19))
for m,s in [(5,[1,4]),(8,[1,5,6])]:check(m,s)
print('All direct checks passed.')
