"""Cross-check three published seeds over Q[L,log(1+x),Li2(-x),Li3(-x),pi^2,zeta(3)].

BDS means Bern, Dixon, Smirnov, hep-th/0505205v3. Transcribed coefficients
in (B2)-(B3), (B5)-(B6), (B7)-(B8) use L_BDS = -L and x_BDS = -x.
The script checks conversions and arithmetic, not the external evaluations.
"""
import sympy as s
L, H, D, T, P, Z = s.symbols('L M D T P Z')
b = -L
Q = s.Rational
# H_1(-x) = -H, H_{0,1}(-x) = D, H_{0,0,1}(-x) = T.
seeds = {
    1: [4, 2*b, -4*P/3,
        -P*H+2*T-7*P*b/6+2*D*b-H*b**2-b**3/3-34*Z/3],
    2: [-4, -5*b, -2*b**2+5*P/2,
        4*(-b*D-T)+2*(b**2+P)*H+2*b**3/3+11*b*P/2+65*Z/3],
    3: [Q(16,9), -5*b/3, -3*P/2,
        3*(T+b*D)-3*(b**2+P)*H/2-11*P*b/12-131*Z/9]
}
W = (L**2+P)*H/2+L*D-T
def a(n):
    return s.factorial(2*n) / s.factorial(n)**4
def cesinger(n):
    lead = 4**n / s.factorial(n)**2
    return [lead, n*a(n)*L, (n*(n-2)*lead/2-(2*n+1)*n*a(n))*P/6,
        -a(n-1)*(2*W-Q(2*n*n-2*n-1,6*n)*P*L+Q(2*(2*n*n-1),n*n)*Z)
        -Q(n*(n*n-6*n+19),6)*lead*Z]
for n, coeffs in seeds.items():
    scale,sgn = [(1,1),(2,-1),(0,1)][n-1]
    for j,rhs in enumerate(cesinger(n)):
        lhs = sgn*sum(coeffs[i]*(scale*L)**(j-i)/s.factorial(j-i) for i in range(j+1))
        if s.expand(lhs-rhs) != 0:
            raise ArithmeticError((n,j,s.expand(lhs-rhs)))
    print(f"n={n} 4/4 match")
