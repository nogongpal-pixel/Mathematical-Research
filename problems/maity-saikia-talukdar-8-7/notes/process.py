import sympy as s
from math import comb
r,z=s.symbols('r z')
Q=1-2*z;L=1-4*z
H=1+2*z;K=1-z
def cent(x):return (int(x)+256)%512-256
def ext(poly):
 return s.expand(sum(c*(z*Q)**int(a//3) for (a,),c in s.Poly(poly,r).terms() if a%3==2))
P=ext(sum((2*r)**i*comb(i+3,3) for i in range(9))*(1+r)*(Q-2*r**2))
P=sum(cent(c)*z**i for (i,),c in s.Poly(P,z).terms())
print('P=',P)
# J1=D P/Q, J2=E times F where F extraction of (1−2r)^2/(1−2t)*L/H*(1−2t)/(1−2r)*P = L/H*(1−2r)*P
# z'=r*(1−2t)/(1+r) K/L; 1/(1+r)=(1-r+r²)/(1+zQ)=(1−r+r²)/(KH)
W=(r-z-r**2)*H
def trunc(p):return s.rem(s.together(p).as_numer_denom()[0],r**3-z*Q,r)/s.together(p).as_numer_denom()[1]
print('w',s.factor(trunc(r*(Q-2*r**2)*(1-r+r**2)/Q)))
V=1
F=0
for i in range(s.degree(P,z)+1):
 if P.coeff(z,i):
  t=s.cancel(ext((1-2*r)*V)*P.coeff(z,i)*L/H)
  F+=t
  print(i,s.factor(t))
 V=trunc(V*W/(L*H))
p,q=s.cancel(F).as_numer_denom()
print('F',s.factor(p),s.factor(q))
a=s.series(F,z,0,20)
print('F mod512',sum(cent(a.coeff(z,i))*z**i for i in range(20)))
assert P==46-192*z-160*z**2+192*z**3
assert s.cancel(F-32*(13-56*z-2*z*z)/(H*L))==0
assert all(cent(s.expand(13-56*z-2*z*z-H*L*(-3+2*z-6*z**2+4*z**3-8*z**4)).coeff(z,i))%16==0 for i in range(7))
print("PASS")
