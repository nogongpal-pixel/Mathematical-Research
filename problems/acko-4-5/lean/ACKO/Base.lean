import KS.ProdBase

namespace ACKO
open KS KS.Jacobi PowerSeries Finset
noncomputable section

def plusProd (n : ℕ) : Series := ∏ i ∈ range n, (1 + q^(i+1))
def invProd (n : ℕ) : Series := ∏ i ∈ range n, geo (i+1)
def evenInv (n : ℕ) : Series := ∏ i ∈ range n, geo (2*(i+1))
def pbar (n : ℕ) : ℤ := cf n (plusProd n * invProd n)
def P : Series := PowerSeries.mk pbar

def U (h s : ℕ) : Series :=
  q^(3*s) * plusProd (h+2*s-1) * evenInv (h+s) * evenInv s
def Y (h N : ℕ) : Series := ∑ s ∈ range N, U h s
def term (h s : ℕ) : Series :=
  q^h * (1-q^h) * (1+q^(h+2*s)) * geo (h+2*s) * U h s
def D (h N : ℕ) : Series := ∑ s ∈ range N, term h s

end
end ACKO
