from fractions import Fraction as Fr
from math import gcd
def rise(Q,x,k):
 b=Fr(1)
 for j in range(k):
  b*=1-x
  x*=Q
 return b
def calc(d,r,n,u):
 assert d%2==1 and d>=5 and r%2==1 and gcd(d,r)==1 and r<=d-4 and (2*n+r)%d==0 and 2*n>=d-r
 q=Fr(2,3)
 Q=q**d
 A=q**r
 L=(2*n+r)//d
 M=n-L
 h=(d-r-2)//2
 l=[0,-(d-2),1,1+u,1-u]+[1]*(d-5)
 assert len(l)==d and sum(l)==0
 s=0
 for k in range(M+1):
  w=(1-A*Q**(2*k))*Q**(h*k)/(1-q)
  for a in l:
   w*=rise(Q,A*q**(a*n),k)/rise(Q,Q*q**(-a*n),k)
  s+=w
 assert s==0,(d,r,n,u)
t=0
for d in range(5,16,2):
 for r in range(-21,d-3,2):
  if gcd(d,r)!=1:continue
  for n in range((d-r)//2,17,d):
   for u in [0,1]:
    calc(d,r,n,u);t+=1
print(t,'terminating rational identities passed')
