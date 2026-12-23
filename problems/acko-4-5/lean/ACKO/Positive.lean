import ACKO.Base

/-!
# Positivity of the finite series D

The Gaussian polynomial is written with two independent parameters, the
number of rows and the number of columns. Its Pascal identity proves
coefficientwise positivity without division in the power-series ring.
-/

namespace ACKO
open KS KS.Jacobi PowerSeries Finset
noncomputable section
namespace Pos

private def NN (F : Series) : Prop := ∀ n : ℕ, 0 ≤ cf n F

private theorem nn_one : NN 1 := by
  intro n
  rw [cf, coeff_one]
  split <;> omega

private theorem nn_geo (j : ℕ) : NN (geo j) := by
  intro n
  rw [cf, geo, coeff_mk]
  split <;> omega

private theorem nn_pow (r : ℕ) : NN (q^r) := by
  intro n
  rw [cf, coeff_X_pow]
  split <;> omega

private theorem NN.add {F G : Series} (hf : NN F) (hg : NN G) : NN (F+G) := by
  intro n
  rw [cf, map_add]
  exact add_nonneg (hf n) (hg n)

private theorem NN.mul {F G : Series} (hf : NN F) (hg : NN G) : NN (F*G) := by
  intro n
  rw [cf, coeff_mul]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hf i.1) (hg i.2)

private theorem inv_step (r : ℕ) : invProd (r+1) = invProd r * geo (r+1) := by
  simp only [invProd, prod_range_succ]

private theorem nn_inv (m : ℕ) : NN (invProd m) := by
  induction m with
  | zero => simpa [invProd] using nn_one
  | succ m ih => rw [inv_step]; exact ih.mul (nn_geo _)

/-- The part of size one alone supplies a positive coefficient in every degree. -/
private theorem inv_pos (m : ℕ) (hm : 0 < m) (n : ℕ) : 0 < cf n (invProd m) := by
  induction m, hm using Nat.le_induction with
  | base => simp [invProd, geo, cf]
  | succ m hm ih =>
    rw [inv_step, cf, coeff_mul]
    apply Finset.sum_pos' (fun i _ => mul_nonneg (nn_inv m i.1) (nn_geo (m+1) i.2))
    refine ⟨(n,0), by simp, ?_⟩
    simpa [geo, cf] using ih

/-- Cancel just the geometric series of index h. -/
private theorem nn_cancel (h m : ℕ) (hh : 0 < h) (hm : h ≤ m) :
    NN ((1-q^h)*invProd m) := by
  induction m, hm using Nat.le_induction with
  | base =>
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hh)
    rw [inv_step, mul_left_comm, geo_mul hh, mul_one]
    exact nn_inv _
  | succ m _ ih =>
    rw [inv_step, ← mul_assoc]
    exact ih.mul (nn_geo _)

private def evenFactors (m : ℕ) : Series := ∏ i ∈ range m, (1-q^(2*(i+1)))

private theorem even_step (m : ℕ) :
    evenFactors (m+1) = evenFactors m * (1-q^(2*(m+1))) := by
  simp only [evenFactors, prod_range_succ]

private theorem einv_step (m : ℕ) :
    evenInv (m+1) = evenInv m * geo (2*(m+1)) := by
  simp only [evenInv, prod_range_succ]

private theorem even_cancel (m : ℕ) : evenFactors m * evenInv m = 1 := by
  unfold evenFactors evenInv
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one (fun i _ => geo_mul (by omega))

private theorem even_as_plus (m : ℕ) : invProd m * evenFactors m = plusProd m := by
  unfold invProd evenFactors plusProd
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [two_mul, pow_add]
  calc
    _ = ((1-q^(i+1))*geo (i+1)) * (1+q^(i+1)) := by ring
    _ = _ := by rw [geo_mul (by omega), one_mul]

/-- The Gaussian binomial coefficient with indices a+b and b at q². -/
private def gaussian (a b : ℕ) : Series := evenFactors (a+b) * evenInv a * evenInv b

private theorem gaussian_zero (a : ℕ) : gaussian a 0 = 1 := by
  have he : evenInv 0 = 1 := by simp [evenInv]
  rw [gaussian, Nat.add_zero, he, mul_one, even_cancel]

private theorem step_factor (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (1-q^(2*(a+b))) * geo (2*a) * geo (2*b) =
    geo (2*b) + q^(2*a) * geo (2*a) := by
  rw [Nat.mul_add, pow_add]
  calc
    _ = ((1-q^(2*a)) * geo (2*a)) * geo (2*b) +
        q^(2*a) * geo (2*a) * ((1-q^(2*b)) * geo (2*b)) := by ring
    _ = _ := by rw [geo_mul (by omega), geo_mul (by omega), one_mul, mul_one]

private theorem gaussian_step (a b : ℕ) :
    gaussian (a+1) (b+1) = gaussian a (b+1) + q^(2*(a+1)) * gaussian (a+1) b := by
  unfold gaussian
  rw [show a+1+(b+1) = (a+(b+1))+1 by omega, show a+1+b = a+(b+1) by omega,
    even_step, einv_step a, einv_step b]
  calc
    _ = evenFactors (a+(b+1)) * evenInv a * evenInv b *
          ((1-q^(2*((a+1)+(b+1)))) * geo (2*(a+1)) * geo (2*(b+1))) := by
            rw [show a+1+(b+1) = (a+(b+1))+1 by omega]
            ac_rfl
    _ = _ := by rw [step_factor _ _ (by omega) (by omega)]; ring

private theorem nn_gaussian (a b : ℕ) : NN (gaussian a b) := by
  induction a generalizing b with
  | zero =>
    have he : evenInv 0 = 1 := by simp [evenInv]
    rw [gaussian, Nat.zero_add, he, mul_one, even_cancel]
    exact nn_one
  | succ a ha =>
    induction b with
    | zero => rw [gaussian_zero]; exact nn_one
    | succ b hb =>
      rw [gaussian_step]
      exact (ha _).add ((nn_pow _).mul hb)

private theorem term_factor (h s : ℕ) (hh : 0 < h) :
    term h s = q^(h+3*s) * ((1-q^h)*invProd (h+2*s)) *
      geo (h+2*s) * gaussian (h+s) s := by
  have hplus : plusProd (h+2*s-1) * (1+q^(h+2*s)) = plusProd (h+2*s) := by
    generalize he : h+2*s = m
    have hm : 0 < m := by omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
    simp [plusProd, prod_range_succ]
  rw [term, U, gaussian, show h+s+s = h+2*s by omega, pow_add q h (3*s)]
  calc
    _ = q^h * q^(3*s) * (1-q^h) * geo (h+2*s) *
          (plusProd (h+2*s-1) * (1+q^(h+2*s))) * evenInv (h+s) * evenInv s := by ac_rfl
    _ = _ := by rw [hplus, ← even_as_plus]; ac_rfl

private theorem nn_term (h s : ℕ) (hh : 0 < h) : NN (term h s) := by
  rw [term_factor h s hh]
  exact (((nn_pow _).mul (nn_cancel _ _ hh (by omega))).mul (nn_geo _)).mul
    (nn_gaussian _ _)

private theorem term_zero (h : ℕ) (hh : 0 < h) : term h 0 = q^h * invProd h := by
  rw [term_factor h 0 hh, gaussian_zero, mul_one]
  simp only [Nat.mul_zero, Nat.add_zero]
  calc
    _ = q^h * invProd h * ((1-q^h)*geo h) := by ac_rfl
    _ = _ := by rw [geo_mul hh, mul_one]

end Pos

open Pos in
/-- Every summand has nonnegative coefficients. The first contributes
strictly in each degree at least h. -/
theorem D_pos (h N n : ℕ) (hh : 0 < h) (hN : 0 < N) (hn : h ≤ n) :
    0 < cf n (D h N) := by
  rw [D, cf, map_sum]
  apply Finset.sum_pos' (fun i _ => nn_term h i hh n)
  refine ⟨0, Finset.mem_range.mpr hN, ?_⟩
  rw [term_zero _ hh, cf, coeff_X_pow_mul', if_pos hn]
  exact inv_pos _ hh _

end
end ACKO
