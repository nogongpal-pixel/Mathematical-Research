import sympy as s
v,z=s.symbols('v z')
def cent(x,n=16):return (int(x)+n//2)%n-n//2
Z=v/(1+v)
P=-3+2*Z-6*Z**2+4*Z**3-8*Z**4
E=(1-3*v)**-4*(1+v)**-2
a,b=s.fraction(s.cancel(P*E))
print(a,s.factor(b))
num=s.expand(a*b.subs(v,-v))
den=s.expand(b*b.subs(v,-v))
print('num',sum(cent(num.coeff(v,i))*v**i for i in range(1,20,2)))
print('den',sum(cent(den.coeff(v,i))*v**i for i in range(0,22,2)))
t=s.symbols('t')
n=sum(cent(num.coeff(v,i))//4*t**(i//2) for i in range(1,20,2))
m=s.Poly(n,t,modulus=2)
print(n,m.factor_list())
print(s.factor(n))
assert all(cent(s.expand(n-(1-t)**5).coeff(t,i),4)==0 for i in range(6))
assert all(cent(s.expand(den-(1-v**2)**10).coeff(v,i),4)==0 for i in range(21))
print("PASS")
