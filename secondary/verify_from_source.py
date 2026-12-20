"""Check Jha (9) from Shalev (12). Model ID: GPT-6 (exact ID unavailable).
Pass the tarball from https://arxiv.org/src/2610.04770v1 as argument.
The source is read as data, with only a restricted polynomial grammar.
"""
import tarfile, re, sys, hashlib
from pathlib import Path
import sympy as S
src=Path(sys.argv[1] if len(sys.argv)>1 else 'shalevsrc.tar.gz')
print('Source SHA256:',hashlib.sha256(src.read_bytes()).hexdigest())
n,x=S.symbols('n x')
d=2*n+1
s=x-S.Rational(1,2)
with tarfile.open(src) as ar:
    tex=lambda f:ar.extractfile('tex/'+f+'.tex').read().decode()
    table=tex('appendix_tables').split(r'\label{tab:PZ}')[1].split(r'\end{tabular}')[0]
    intro=tex('introduction')
    bb=tex('borwein_bradley_identities')
def poly(p):
    p=p.replace(' ','').replace('{','').replace('}','')
    if '(' in p:
        assert p.count('(')==p.count(')')==1 and p.endswith(')')
        a,b=p[:-1].split('(')
        return poly(a)*poly(b)
    ans=0
    for term in re.findall(r'[+-]?[^+-]+',p):
        m=re.fullmatch(r'([+-]?)(\d*)(n(?:\^\d+)?)?',term)
        assert m and (m[2] or m[3]),term
        deg=(int(m[3][2:] or '1') if m[3] else 0)
        ans+=(-1 if m[1]=='-' else 1)*int(m[2] or '1')*n**deg
    return ans
f=[None,6*s,12*s**2,10*s**3,3*s**4]
P=poly(re.search(r'\\Pz\(n\)\s*&=\s*(4528[^,]+),',intro)[1])
lins=re.findall(r'P_\{\\rZ,([1-4])\}&=([^,.\n]+)',bb)
assert len(lins)==4
for k,p in lins:
    j=int(k)
    P+=[0,2,8,-16,-16][j]*f[j]*poly(p)/d**j
seen=set()
for row in table.splitlines():
    if not row.startswith('$f_'): continue
    a=re.findall(r'\$([^$]+)\$',row)
    assert len(a)==4
    for name,frac in [a[:2],a[2:]]:
        assert name not in seen
        seen.add(name)
        mono=S.Integer(1)
        for part in name.split('f_')[1:]:
            m=re.fullmatch(r'(\d)(?:\^\{(\d)\})?',part)
            mono*=f[int(m[1])]**int(m[2] or 1)
        sign=-1 if frac.startswith('-') else 1
        num,den=frac.lstrip('-').removeprefix(r'\frac{')[:-1].split('}{(',1) if '}{(' in frac else frac.lstrip('-').removeprefix(r'\frac{')[:-1].split('}{',1)
        assert den=='2n+1' or re.fullmatch(r'2n\+1\)\^\{[1-5]\}',den),den
        power=1 if den=='2n+1' else int(den[-2])
        P+=sign*mono*poly(num)/d**power
assert len(seen)==40
P=S.cancel(P)
H=566*n**4+579*n**3+107*n**2-75*n-25
assert S.cancel(P.subs(x,0)-256*n**4*(n+1)*H/d**5)==0
print('Eqs. (6), (14), (33) and all 40 entries of Table 4 PASS')
def coef(q):
    return S.series(S.cancel(q),x,0,6).coeff(x,5)
def zterm(i):
    # Eq. (12), in its original product form.
    h=S.S.Half
    rf=S.rf
    w=rf(h,i)**5*S.prod(rf(S.Rational(a,b),i) for a,b in [(1,3),(2,3),(1,4),(3,4)])*S.Rational(-27,256)**i/S.factorial(i)**9
    T=w*P.subs(n,i)
    for k in range(i):
        T*=(1+2*s/(2*k+1))**3*(1+6*s/(2*k+1))*(1-4*s*s/(2*k+1)**2)**3
    for k in range(2*i): T*=1+6*s/(2*k+1)
    for k in range(1,i+1): T/=(1-2*s/k)**3
    for k in range(1,2*i+2): T/=(1+2*s/k)**3
    return S.factor(T)
assert [coef(zterm(i)) for i in range(3)]==[-864,6462,S.Rational(1549,120)]
rhs=768*s**3*(3*S.tan(S.pi*x)-S.tan(S.pi*x)**3)/S.pi
assert coef(rhs)==288*S.pi**4/5
print('RHS and n = 0, 1, 2, directly from Eq. (12) PASS')
# Leading term of (31) divided by B_n, with a=n!, b=(2n)!, c=(3n)!
a,b,c=S.symbols('a b c')
lead=(c*d**3/(a**2*b**2)*P.subs(x,0)*9*(a/n)**6*(a/(n*(n-1)))*a**3*(b/(2*n*(2*n-1)))/(8*((n+1)*a)**3*b**3))
A=144*H/(n**4*(n-1)*(n+1)**2*(2*n-1)*d**2)
assert S.cancel(lead/(c*a**5/b**4)-A)==0
J=(566*n**2-445*n+89)/(n**4*(2*n-1)*(3*n-1))
R=-9216*(2*n-1)**2/(n**4*(n-1)*(3*n-1))
q=-3*(3*n+1)*(3*n+2)*(n+1)**2/(16*(2*n+1)**4)
assert S.cancel(q*R.subs(n,n+1)-R-A-144*J)==0
B=lambda j:(-1)**j*S.binomial(3*j,j)/S.binomial(2*j,j)**3
assert B(2)*R.subs(n,2)==-72 and B(1)*J.subs(n,1)==-S.Rational(315,8)
assert 5598+72+144*B(1)*J.subs(n,1)==0
print('All n >= 2, factorial reduction and telescoping including endpoints PASS')
