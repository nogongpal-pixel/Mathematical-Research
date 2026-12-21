"""Exact symbolic checks of the research note's coefficient assembly.

Inputs are the one- and two-gap table, moment rules and scalar integral
identities, all derived in the note. No numerical sample determines n.
"""
import sympy as sp
from moments import (
    n, k, T, av, B, X, Y, Z, W, X2, Y2, Z2, W2,
    F1, F2, F3, F4, F5, F6, F7, F8, F9, F10, F11, F12,
)


def check(lhs, rhs):
    remainder = sp.cancel(lhs-rhs)
    if remainder != 0:
        raise ArithmeticError(remainder)


L, H, z2, z3 = sp.symbols('L H z2 z3')
ix, tx, ax, az = sp.symbols('Ix Tx Ax Az')
iz = 2*z2 + L**2/2 - ix
tz = tx - L*(ix+iz) + L**3/3
bx, bz = -z2*L-z3-az, z2*L-z3-ax
kx, kz = L*ix-tx-2*bx, -L*iz-tz-2*bz
U = n*n*T/(2*(2*n-1))
check(av(B), -n*T)
check(av(B*B), n)
check(av(F1), av(F4))
check(av(F4), av(F6))
check(av(F3), n*U)
check(av(F10), n*U)
check(av(F5), 2*n*U)
check(av(F9), av(F11))

# Work with the normalized q-expansion at q=-epsilon.
a2 = av(X)*ix + av(Y)*iz + (av(W) + av(Z)/2)*z2
c2 = av(2*k*k + n/2)*z2 + av(B*B)*L**2/2 - 2*a2
check(c2, (n*(n-2)/2 - (2*n+1)*n*T)*z2)

dx = av(B*X)*L*ix + av(X)*(ax-kx) - 2*av(k*X)*bx - av(X2)*tx
dy = av(B*Y)*L*iz - 2*av(k*Y)*az + av(Y)*(-bz-kz) - av(Y2)*tz
dz = av(B*Z)*L*z2/2 - (3*av(Z2)+av(Z))*z3/4
dw = av(B*W)*L*z2 - (av(W)+2*av(W2))*z3
pairs = ((av(F1)+av(F2))*tx + av(F1)*(z2*L+z3+tz)
         + av(F3)*(2*z3-L**3/6-H)
         + (av(F7)+3*av(F8)/4+av(F9)+2*av(F12))*z3)
bulk = (av(8*k**3+n-2*k)*z3/3 + av(B*(2*k*k+n/2))*z2*L
        + av(B**3)*L**3/6)
c3 = bulk-2*(dx+dy+dz+dw+pairs)
check(c3, n*U*(2*H-(2*n**2-2*n-1)*z2*L/n + 2*(2*n**2-1)*z3/n**2)
      + n*(n**2-6*n+19)*z3/6)
print("All normalized coefficients through q^3 agree identically in n.")

# Section 7. Extract coefficients of y^n, divided by C_n.
# Use [y^n] v^j J_j / C_n = n falling j.
check(n*U*2*(2*n-1)/n**3, T)
check(c2+n*z2/2, z2*(n*(n-1)-2*(2*n+1)*n*T)/2)
v2i1sq = 4*(n-1)*U
v2i0sq = 4*n*U
v3i0i1 = 4*(n-1)*n*U
rhs3 = -(v2i0sq*H-z2*(v3i0i1+v2i1sq)*L
         + z3*(n*(n-1)*(n-2)-3*n*(n-1)+6*(v2i1sq+n*T))/3)/2
check(-c3+n*z2*n*T*L/2+7*n*z3/3, rhs3)
print("Bessel generating function agrees through relative order epsilon^3.")
