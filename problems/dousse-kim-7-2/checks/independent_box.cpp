// Build: g++ -O2 -std=c++17 independent_box.cpp -lgmpxx -lgmp -o independent_box
//
// Independent finite audit for the proposed proof of Dousse--Kim 7.2.
// All coefficient entries are ordinary signed GMP integers. No packed digits.
//
// P(z) = sum_m F(m,n) z^m = 1/(1-z) prod_{j=1}^n (1+z q^j)/(1-z q^j).
// Telescoping under z -> zq gives
// (1-z)(1+z q^(n+1)) P(z) = (1+zq)(1-z q^(n+1)) P(zq).
// Thus (1-q^m) F_m = (1+q^m-q^(n+1)-q^(m+n)) F_(m-1)
//                       + (q^(n+1)-q^(m+n)) F_(m-2).
// This is an induction in width at FIXED n. Every entry is computed from
// previous coefficients. The top m vanishing entries also check exact division.
#include <gmpxx.h>
#include <algorithm>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <tuple>
#include <vector>
using namespace std;
using Z = mpz_class;
using Poly = vector<Z>;
void ensure(bool x, const char* label) {if (!x) throw runtime_error(label);}
Z choose(int n, int k) {
    Z y;
    mpz_bin_uiui(y.get_mpz_t(), n, k);
    return y;
}
void shift(Poly& out, int amount, int sign, const Poly& in) {
    ensure(in.empty() || amount + in.size() <= out.size(), "shift exceeds degree");
    for (int j=0; j<int(in.size()); ++j) {
        if (sign > 0) out[j+amount] += in[j]; else out[j+amount] -= in[j];
    }
}
Poly next_row(int m, int n, const Poly& a, const Poly& b) {
    const int deg = m*n;
    Poly f(deg+m+1);
    shift(f,0,1,a); shift(f,m,1,a);
    shift(f,n+1,-1,a); shift(f,m+n,-1,a);
    shift(f,n+1,1,b); shift(f,m+n,-1,b);
    for (int j=m;j<=deg+m;++j) f[j] += f[j-m];
    for (int j=deg+1;j<=deg+m;++j) ensure(f[j]==0,"nonzero remainder");
    f.resize(deg+1);
    return f;
}
int main() {
    const int limit = 99;
    const int old_max = 873;
    const int extrap = 3;
    map<tuple<int,int,int>, Z> central;
    long nt=0, nv=0, rows=0, zeros=0;
    Z maxMass=0, maxCoeff=0;
    for(int n=1;n<=old_max + extrap*120;++n) {
        Poly a={1}, b={};
        const int width = n<=limit ? n : 6;
        for(int m=1;m<=width;++m) {
            Poly f=next_row(m,n,a,b);
            ++rows;
            ensure(f.front()==1 && f.back()==2,"extreme coefficient");
            if (m==4 && n==4)
                ensure(f==Poly({1,2,4,8,14,20,28,36,40,42,40,32,24,16,8,4,2}),"DK Table 1");
            Z mass=0, expected=0;
            bool falling=false;
            for (int j=0;j<=m*n;++j) {
                ensure(f[j]>0,"coefficient positivity");
                mass+=f[j];
                if(n<=old_max) maxCoeff=max(maxCoeff, f[j]);
                if(j>0 && f[j]<f[j-1]) falling=true;
                if(falling) ensure(f[j]<=f[j-1],"unimodality");
                if(m*n < 2*j && 2*j < m*n+m) {
                    Z c=f[j]*2-f[j-1]-f[j+1];
                    if (n<=old_max) {++nt; if(c==0) ++zeros;}
                    else ++nv;
                    ensure(c>=0,"second difference sign");
                    if(m<=6) central[{m,n,2*j-m*n}]=c;
                }
            }
            for (int i=0;i<=m;++i)
                expected += (choose(m,i)*choose(n,i))<<i;
            ensure(mass==expected,"Delannoy mass");
            if(n<=old_max) maxMass=max(maxMass,mass);
            b=move(a); a=move(f);
        }
    }
    cout<<"full polynomials, including extrapolation: "<<rows<<"\n";
    cout<<"original central checks: "<<nt<<", zeros: "<<zeros<<"\n";
    cout<<"additional central checks: "<<nv<<"\n";
    cout<<"maximum mass ("<<mpz_sizeinbase(maxMass.get_mpz_t(),2)<<" bits): "<<maxMass<<"\n";
    cout<<"maximum coefficient ("<<mpz_sizeinbase(maxCoeff.get_mpz_t(),2)<<" bits): "<<maxCoeff<<"\n";
    ensure(nt==84269 && mpz_sizeinbase(maxMass.get_mpz_t(),2)==248, "grid mismatch");
    long predicted = 0;
    for(int m=3;m<=6;++m) {
        int A=4*m*m+10, p=2;
        for(int i=1;i<=m;++i) p=lcm(p,2*i);
        int starts=0;
        Poly mins(m);
        for(int r=1;r<m;++r) for(int u=A;u<A+p;++u) {
            if((m*u+r)%2!=0) continue;
            ++starts;
            Poly coeff(m);
            for(int k=0;k<m;++k) {
                Z c=0;
                for(int t=0;t<=k;++t) {
                    Z term=choose(k,t)*central.at({m,u+p*t,r});
                    c += (k-t)%2==0 ? term : -term;
                }
                ensure(c>=0,"negative Newton coefficient");
                if (starts==1 || mins[k]>c) mins[k]=c;
                coeff[k]=c;
            }
            for(int t=m;t<m+extrap;++t) {
                Z pred=0;
                for(int k=0;k<m;++k) pred+=choose(t,k)*coeff[k];
                ensure(pred==central.at({m,u+p*t,r}),"failed extrapolation");
                ++predicted;
            }
        }
        cout<<"width "<<m<<" start "<<A<<" step "<<p<<" progressions "<<starts<<" minima";
        for(const auto &x:mins) cout<<" "<<x;
        cout<<"\n";
    }
    cout<<"out-of-interpolation predictions checked: "<<predicted<<"\nPASS\n";
}
