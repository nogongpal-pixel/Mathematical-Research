"""Independent checks for Andrews–Chan–Kim–Osburn (4.5).
Run with Python 3.9+ and the standard library. All arithmetic is integral.
The direct combinatorial model below uses only the ordinary (unmarked)
component. Forbidden part sizes are treated as a set in that model.
"""
from math import isqrt


def require(ok, what):
    if not ok:
        raise ArithmeticError(what)


def overpartitions(N):
    p = [1] + [0]*N
    for i in range(1, N+1):
        for j in range(N, i-1, -1):
            p[j] += p[j-i]
        for j in range(i, N+1):
            p[j] += p[j-i]
    return p


def ackosums(k, p, merge=False):
    """Rows [A,B] of the two defining sums. merge=True treats a repeated ban once."""
    N = len(p)-1
    ab = [[0]*(N+1) for _ in (0,1)]
    for r in range(1,isqrt(2*N)+1):
        S = r*(2*k-1)+r*(r-1)//2
        T = r*(r+1)//2
        U = 2*r+2*k
        if S>N:
            break
        shifts = [(0,1), (T,-1)]
        if not merge or T!=U:
            shifts += [(U,-1), (U+T,1)]
        row = ab[(r+1)%2]
        for shift, sign in shifts:
            for j in range(S+shift,N+1):
                row[j] += sign*p[j-S-shift]
    return ab


def enumerate_unmarked(n):
    """Enumerate all ordinary components of weight <= n for k=1.
    The marked component is an independent partition into distinct parts.
    Count each successful length separately. No q-series for A or B is used.
    """
    distinct = [1]+[0]*n
    for i in range(1,n+1):
        for j in range(n,i-1,-1):
            distinct[j] += distinct[j-i]
    count = [0]*(n+2*isqrt(2*n)+5)
    totals = [0]*(isqrt(2*n)+1)
    def visit(rest,largest):
        for r in range(1,len(totals)):
            if count[r]==0:
                break
            T,U = r*(r+1)//2, 2*r+2
            if count[T]==int(T<=r) and not count[U]:
                totals[r] += distinct[rest]
        for j in range(1,min(largest,rest)+1):
            count[j]+=1
            visit(rest-j,j)
            count[j]-=1
    visit(n,n)
    return totals[1:]


def main():
    """Compare the two interpretations in Section 5 of the paper."""
    p = overpartitions(45)
    A, B = ackosums(1, p)
    altA, altB = ackosums(1, p, merge=True)
    print("The two exclusions coincide at k=1, r=4, T=V=10.")
    for n in (5, 20, 45):
        lengths = enumerate_unmarked(n)
        odd, even = sum(lengths[::2]), sum(lengths[1::2])
        require((odd, even) == (altA[n], altB[n]), ("enumeration", n))
        correction = (p[n-20] if n >= 20 else 0) - (p[n-30] if n >= 30 else 0)
        require(A[n] == odd and even-B[n] == correction, ("correction", n))
        print(f"k=1 n={n}")
        print(f"  Defining series    A={A[n]} B={B[n]} difference={A[n]-B[n]}")
        print(f"  One exclusion      A={odd} B={even} difference={odd-even}")
        print(f"  Counts by length   {lengths}")
    require((A[45], B[45], altB[45]) == (1091629, 1062040, 1091634), "n=45")
    print(f"Correction at n=45: pbar(25)-pbar(15)={p[25]}-{p[15]}={p[25]-p[15]}")
    table = [sum(ackosums(k,p,True)[i][5] for k in range(1,4)) for i in [0,1]]
    require(table == [8,4], "Table 1 of ACKO")
    print("Table 1 of ACKO, all k, n=5, odd/even:", table)


if __name__ == "__main__":
    main()
