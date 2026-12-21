"""Verify the finite and quasipolynomial cases of Dousse--Kim 7.2. Python 3.9+."""
from math import lcm
def test(limit=99):
    small=6
    period={m:2*lcm(*range(1,m+1)) for m in range(3,small+1)}
    start={m:4*m*m+10 for m in period}
    N=max([limit]+[start[m]+m*period[m]-1 for m in period])
    # The exact total at q=1 bounds every coefficient in each row.
    mass=[1]*(max(limit,small)+1)
    maxmass=0
    for n in range(1,N+1):
        active=limit if n<=limit else small
        prev=1
        for m in range(1,active+1):
            prev,mass[m]=mass[m],mass[m]+mass[m-1]+prev
        maxmass=max(maxmass,mass[active])
    w=maxmass.bit_length()
    mask=(1<<w)-1
    pol=[1]*(max(limit,small)+1)
    values={}
    count=0
    for n in range(1,N+1):
        active=limit if n<=limit else small
        prev=1
        for m in range(1,active+1):
            prev,pol[m]=pol[m],pol[m]+((pol[m-1]+prev)<<(w*n))
            if m>n or m<3:continue
            for r in range(1+(m*n+1)%2,m,2):
                d=(m*n+r)//2
                assert m*n < 2*d < m*n+m
                t=pol[m]>>(w*(d-1))
                val=2*((t>>w)&mask)-(t&mask)-((t>>(2*w))&mask)
                if val<0: raise ArithmeticError(('curvature',m,n,r,val))
                count+=1
                if m<=small and start[m]<=n<start[m]+m*period[m]:
                    values[m,n,r]=val
    print('N',N,'bits',w,'direct checks',count)
    for m,p in period.items():
        records=[]
        for n in range(start[m],start[m]+p):
            for r in range(1+(m*n+1)%2,m,2):
                seq=[values[m,n+i*p,r] for i in range(m)]
                forward=[]
                for j in range(m):
                    forward.append(seq[0])
                    seq=[x-y for x,y in zip(seq[1:],seq)]
                if min(forward)<0: raise ArithmeticError((m,n,r,forward))
                records.append(forward)
        print(m,p,start[m],len(records),list(map(min,zip(*records))))
if __name__=='__main__':test()
