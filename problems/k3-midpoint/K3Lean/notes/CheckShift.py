"""Exact finite algebra for Shift.md. Uses SymPy 1.14.0.
The test concerns Taylor coefficients only. It gives no analytic error bound."""
import sympy as sp

h, u = sp.symbols("h u", positive=True)
jet = sp.symbols("f0:9")
half = sp.S.Half

def f(offset, n):
    """Taylor jet of the nth derivative at z+offset*h about z."""
    return sum(jet[n+i]*(offset*h)**i/sp.factorial(i) for i in range(len(jet)-n))

def T(a, n=0):
    """Complex expression before taking Re. For n=1, v-derivative is minus Im."""
    return (f(a+1,n)-h*f(a+1,n+1)+3*h**2*f(a+1,n+2)/8
            -h**2*(u+a*h)*f(a+1,n+3)/24)

def P(a, n=0):
    """Complex expression before taking Im. For n=1, v-derivative is Re."""
    return f(a,n)-h**2*f(a,n+2)/8-h**2*(u+a*h)*f(a,n+3)/24

def verify(name, expr, degree, expected):
    expr = sp.expand(expr)
    coeffs = [expr.coeff(h, j) for j in range(degree+1)]
    assert all(v == 0 for v in coeffs[:-1]), (name, coeffs)
    assert sp.expand(coeffs[-1]-expected) == 0, (name, coeffs[-1])
    print(f"{name}: coeff[0..{degree}] = {coeffs}")

A = (T(1)-T(0))/h - P(half,1)
B = -h*T(0,1) + P(half)-P(-half)
B0 = (-h*T(0,1)/2 + P(half)-jet[0]).subs(u, 0)
verify("A", A, 3, -u*jet[5]/24)
verify("B", B, 4, (u*jet[5]-jet[4])/24)
verify("B0", B0, 4, -17*jet[4]/384)
for expr in [A,B,B0]:
    assert sp.expand(expr).subs(dict.fromkeys(jet[3:],0)) == 0
x = sp.symbols("x", positive=True)
J = -x**2*sp.log(x)/sp.pi+x**2/(2*sp.pi)
tip = (J-h*J.diff(x)+3*h**2*J.diff(x,2)/8).subs(x,h)
adjust = h**2*(sp.Rational(3,2)-sp.log(4))/(4*sp.pi)
green = h**2*(sp.log(h/4)+half)/(4*sp.pi)
assert sp.simplify(sp.expand_log(tip+adjust-green)) == 0
print("PASS: Taylor coefficients, quadratic cancellation, normalized tip")
