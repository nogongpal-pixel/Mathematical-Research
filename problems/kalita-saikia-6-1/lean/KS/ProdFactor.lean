import KS.ProdGauss

/-!
Coefficientwise stabilization of the defining products.
-/
namespace KS
open Finset PowerSeries Jacobi
noncomputable section

namespace Jacobi

def y (j : ℕ) : Series := geo j - 1
def pFactor (j : ℕ) : Series := 1+4*y j

theorem pFactor_one {i j : ℕ} (h : i < j) : Agree i (pFactor j) 1 := by
  intro n hn
  have hf := (geo_one h n hn)
  have hz : cf n (y j) = 0 := by rw [y,cf,map_sub,← cf,hf]; simp [cf]
  have ha : pFactor j = 1 + (y j + y j) + (y j + y j) := by rw [pFactor]; ring
  rw [ha,cf,cf]
  unfold cf at hz
  simp only [map_add,hz,add_zero]

theorem thetaFactor_one {i j : ℕ} (h : i < j) :
    Agree i (thetaFactor j) 1 := by
  have h1 := factor_one h
  have h2 := geo_one (i:=i) (j:=2*j) (by omega)
  simpa only [thetaFactor, plusGeo, mul_one] using h1.mul (h1.mul h2)

def product (f : ℕ → Series) : Series :=
  mk fun n => cf n (∏ i ∈ range n, f (i+1))

theorem product_agree (f : ℕ → Series) (h : ∀ {i j : ℕ}, i < j → Agree i (f j) 1) (n : ℕ) :
    Agree n (product f) (∏ i ∈ range n, f (i+1)) := by
  intro m hm
  rw [product,cf,coeff_mk]
  induction n, hm using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [prod_range_succ]
    have h1 := (Agree.refl (∏ i ∈ range n, f (i+1))).mul (h (show m < n+1 by omega))
      m (le_refl m)
    rw [h1, mul_one, ih]

end Jacobi

/-- j-th generating factor, for j ≥ 1. -/
def term (j : ℕ) : Series := (1+3*q^j) * plusGeo j

/-- The generating function of Kalita–Saikia (1.1), before raising to k. -/
def F : Series := product term
def P : Series := product pFactor

theorem term_spec {j : ℕ} (hj : 0 < j) : term j * (1+q^j) = 1+3*q^j := by
  rw [term, mul_assoc, mul_comm (plusGeo j), plusGeo_mul hj, mul_one]

theorem term_factor {j : ℕ} (hj : 0 < j) : term j = thetaFactor j * pFactor j := by
  rw [term, thetaFactor, pFactor, y]
  linear_combination -4 * plusGeo j * geo_mul hj

theorem term_one {i j : ℕ} (h : i < j) : Agree i (term j) 1 := by
  rw [term_factor (by omega)]
  simpa only [mul_one] using (thetaFactor_one h).mul (pFactor_one h)

theorem M_product (k n : ℕ) :
    cf n (F^k) = cf n ((∏ i ∈ range n, term (i+1))^k) :=
  (product_agree term term_one n).pow k n (le_refl n)

theorem F_factor : F = (1+2*A)*P := by
  ext n
  change cf n F = cf n _
  rw [F, product_agree term term_one n n (le_refl n)]
  simp_rw [term_factor (Nat.succ_pos _)]
  rw [prod_mul_distrib]
  exact (theta_agree n).mul
    (show Agree n (∏ i ∈ range n, pFactor (i+1)) P from
      fun i hi => (product_agree pFactor pFactor_one n i hi).symm) n (le_refl n)

end
end KS
