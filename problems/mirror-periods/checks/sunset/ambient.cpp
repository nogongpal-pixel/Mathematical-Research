// Model ID: GPT-6 (exact ID unavailable).
// Outward-rounded integer intervals for the ambient series.
// Each entry is scaled by 2^prec. Descending k retains the previous
// row at k-1 and makes the new row at k+1 available.
#include <gmpxx.h>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using Z = mpz_class;
using U = unsigned long;
struct Ball { Z lo, hi; };
static void step(Z &out, const Z &up, const Z &left,
                 const Z &a, const Z &b, const Z &c,
                 U n, U k, U m, bool upper) {
    mpz_mul_ui(out.get_mpz_t(), up.get_mpz_t(), (n-k)*n*n);
    mpz_addmul_ui(out.get_mpz_t(), a.get_mpz_t(), k*m*m);
    mpz_addmul_ui(out.get_mpz_t(), b.get_mpz_t(), 2*k*m);
    mpz_addmul_ui(out.get_mpz_t(), c.get_mpz_t(), k);
    mpz_submul_ui(out.get_mpz_t(), left.get_mpz_t(), n*n);
    if (upper) mpz_cdiv_q_ui(out.get_mpz_t(), out.get_mpz_t(), n*n*m);
    else mpz_fdiv_q_ui(out.get_mpz_t(), out.get_mpz_t(), n*n*m);
}
static Z floorDiv(const Z &v, const Z &w) {
    Z q; mpz_fdiv_q(q.get_mpz_t(), v.get_mpz_t(), w.get_mpz_t());
    return q;
}
static Z ceilDiv(const Z &v, const Z &w) {
    Z q; mpz_cdiv_q(q.get_mpz_t(), v.get_mpz_t(), w.get_mpz_t());
    return q;
}
static void emit(const Ball &b, const Z &scale) {
    if (b.lo > b.hi) throw std::logic_error("reversed interval");
    std::cout << floorDiv(b.lo,scale) << ' ' << ceilDiv(b.hi,scale) << '\n';
}
int main(int argc,char **argv) {
    if (argc!=7) return 1;
    const U n=std::stoul(argv[1]), p=std::stoul(argv[2]), q=std::stoul(argv[3]);
    const U kappa=std::stoul(argv[4]), M=std::stoul(argv[5]), prec=std::stoul(argv[6]);
    if (!(6<=n && n<=122 && n%4==2 && 0<p && p<q && q<=100 &&
          0<kappa && kappa<=100 && 0<M && M<=4000 && prec>=128 && prec<=4096))
        return 2;
    static_assert(sizeof(U)>=8,"64-bit unsigned long required");
    const Z S=Z(1)<<prec, D=Z(1)<<kappa;
    // The wider series variable is in [p/q, pD/(q(D-1))].
    const Z num=p*D,den=q*(D-1);
    if (!(num<den)) return 3;
    std::vector<std::vector<Ball>> v(n+2,std::vector<Ball>(n+2));
    Z falling=1;
    for(U k=0; k<n; ++k) {
        v[k][k+2]={floorDiv(S,falling),ceilDiv(S,falling)};
        falling*=n-k;
    }
    Z powLo=S,powHi=S,powBaseHi=S;
    std::vector<Ball> B(n);
    B[0]={S*S,S*S};
    Ball H;
    const Z zero=0;
    for(U m=1; m<M; ++m) {
        for(int row=static_cast<int>(n); row>=0; --row) {
            const U k=row;
            for(U j=2; j<n+2; ++j) {
                auto &x=v[k][j];
                const auto &up=v[k+1][j], &left=v[k][j-1];
                const auto &prev=v[k?k-1:0];
                step(x.lo,up.lo,left.hi,k?prev[j].lo:zero,k?prev[j-1].lo:zero,
                         k?prev[j-2].lo:zero,n,k,m,false);
                step(x.hi,up.hi,left.lo,k?prev[j].hi:zero,k?prev[j-1].hi:zero,
                         k?prev[j-2].hi:zero,n,k,m,true);
                if (x.hi<x.lo) throw std::logic_error("reversed update");
            }
        }
        powLo=floorDiv(p*powLo,Z(q));
        powBaseHi=ceilDiv(p*powBaseHi,Z(q));
        powHi=ceilDiv(num*powHi,den);
        if (v[0][2].lo<0 || powLo<0 || powLo>powBaseHi || powBaseHi>powHi)
            throw std::logic_error("power or moment precision insufficient");
        H.lo+=floorDiv(v[0][2].lo*powLo,Z(m));
        H.hi+=ceilDiv(v[0][2].hi*powBaseHi,Z(m));
        for(U j=0; j<n; ++j) {
            const Ball &x=v[0][j+2];
            B[j].lo+=x.lo*(x.lo<0 ? powHi : powLo);
            B[j].hi+=x.hi*(x.hi<0 ? powLo : powHi);
        }
    }
    emit(H,S);
    for(const auto &b:B) emit(b,S);
}
