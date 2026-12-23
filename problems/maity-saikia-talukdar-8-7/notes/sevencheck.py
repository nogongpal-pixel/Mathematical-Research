from flint import fmpz_mpoly_ctx
C=fmpz_mpoly_ctx.get(['k','x'])
k0,x0=C.gens()
unit=C.constant(1)
def poly(z):return C.constant(z) if type(z)==int else z
class Rat:
 def __init__(self,p,q=1):
  self.p=poly(p);self.q=poly(q)
  g=self.p.gcd(self.q)
  self.p//=g;self.q//=g
  assert self.q
 def __add__(a,b):
  b=rat(b);return Rat(a.p*b.q+a.q*b.p,a.q*b.q)
 __radd__=__add__
 def __neg__(a):return Rat(-a.p,a.q)
 def __sub__(a,b):return a+(-b)
 def __rsub__(a,b):return b+(-a)
 def __mul__(a,b):
  b=rat(b);return Rat(a.p*b.p,a.q*b.q)
 __rmul__=__mul__
 def __truediv__(a,b):
  b=rat(b);return Rat(a.p*b.q,a.q*b.p)
 def __rtruediv__(a,b):return rat(b)/a
 def __pow__(a,n):
  if n<0:return (1/a)**(-n)
  return Rat(a.p**n,a.q**n)
 def __repr__(a):return f"({a.p})/({a.q})"
def rat(b):return b if isinstance(b,Rat) else Rat(b)
k,x=Rat(k0),Rat(x0)
U=-k**3/(k+1)
t=k**3*(k+x)/((k+1)*x**3)
F=(k**4*x-k**4+3*k**3*x**2+3*k**2*x**3+3*k**2*x**2+k*x**4+2*k*x**3+x**4-x**3).p
def times(L,R):
 out=[Rat(0) for _ in range(7)]
 for j,u in enumerate(L):
  for i,w in enumerate(R):
   if w.p and u.p:out[(i+j)%7]+=u*w*(1 if i+j<7 else U)
 return out
def pw(L,n):
 out=[Rat(1)]+[Rat(0)]*6
 for i in range(n):out=times(out,L)
 return out
A=list(map(rat,[1,1,1/k,0,-(1+k)/k**2,0,0]))
B=list(map(rat,[1,0,0,1/x,0,-(k+x)/U,-x/(U*(k+x))]))
X=pw(A,3);Y=pw(B,3)
print('Y3',Y[3].p.factor())
def mod(p,n):
 return C.from_dict({ij:int(c)%n for ij,c in p.to_dict().items() if int(c)%n})
def rem(p,n):
 p=mod(p,n)
 while p and p.degrees()[1]>=4:
  d=int(p.degrees()[1])
  lead=C.from_dict({(i,d-4):c for (i,j),c in p.to_dict().items() if j==d})
  p=mod((k0+1)*p-lead*F,n)
 return p
def test(P,m):
 print(P.p.degrees(),P.q.degrees(),flush=True)
 z=rem(P.p,m);print('remainder',z.degrees(),str(z)[:170],flush=True)
 assert not z
def star(k):
 R=k-1/(1+k)-(1+k)/k
 return R*R+R+1
Astar=star(k);Bstar=star(t)
D=pw(A,14)
test(D[0]-1-Astar**2,2)
r=(X[3]+U*X[6]*Y[4])/(U**3*X[6]**4)
s=1-r
R=Astar**3*r*(1+r*s)+Bstar*s/r+Astar**6*r**5*s+1/r
P=times(D,Y)[0]
print('Pmod2')
test(P-1,2)
print('Pmod4')
test(P+1-2*R,4)
