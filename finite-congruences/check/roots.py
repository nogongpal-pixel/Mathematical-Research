from math import gcd
from functools import cache
def prime(x):
 return x>1 and all(x%j for j in range(2,int(x**.5)+1))
@cache
def choose(n):
 for p in range(n+1,1000000,n):
  if prime(p) and p>3:
   for t in range(2,p):
    q=pow(t,(p-1)//n,p)
    if any(pow(q,j,p)==1 for j in range(1,n)):continue
    if pow(q,n,p*p)==1:q+=p
    return p,q
def calc(d,r,n):
 p,q=choose(n)
 m=p**4
 Q=pow(q,d,m)
 A=pow(q,r,m)
 M=((d-2)*n-r)//d
 h=(d-r-2)//2
 s=0;z=1
 for k in range(n):
  s=(s+(1-A*pow(Q,2*k,m))*pow(z,d,m)*pow(Q,h*k,m))%m
  if k in [M,n-1]:assert s==0,(d,r,n)
  if k<n-1:z=z*(1-A*pow(Q,k,m))*pow(1-pow(Q,k+1,m),-1,m)%m
count=0
for d in range(5,30,2):
 for r in range(-39,d-3,2):
  if gcd(d,r)!=1:continue
  for n in range((d-r)//2,120,d):
   calc(d,r,n);count+=1
print(count,'tests at q of order n modulo a test prime, check modulo its fourth power')
