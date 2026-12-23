import ACKO.Base

/-!
# Coefficientwise limit of the positive expansion

For large `h` the two long products in `U h s` stabilize. The remaining sum
is a finite form of Euler's identity for the odd reciprocal factors.
-/

namespace ACKO
open KS KS.Jacobi PowerSeries Finset
noncomputable section
namespace Limit

def euler (r N : ℕ) : Series := ∑ s ∈ range N, q^(r*s) * evenInv s

private theorem even_step (s : ℕ) :
    (1 - q^(2*(s+1))) * evenInv (s+1) = evenInv s := by
  rw [evenInv, evenInv, prod_range_succ, mul_left_comm, geo_mul (by omega), mul_one]

private theorem row_step (r s : ℕ) :
    q^(r*(s+1)) * evenInv (s+1) - q^((r+2)*(s+1)) * evenInv (s+1)
      = q^r * (q^(r*s) * evenInv s) := by
  rw [Nat.add_mul, pow_add, ← sub_mul, ← mul_one_sub, mul_assoc, even_step,
      Nat.mul_succ, pow_add, mul_comm (q^(r*s)), mul_assoc]

private theorem euler_diff (r N : ℕ) :
    euler r (N+1) - euler (r+2) (N+1) = q^r * euler r N := by
  simp only [euler, sum_range_succ', Nat.mul_zero, add_sub_add_right_eq_sub,
    ← sum_sub_distrib, row_step, mul_sum]

private theorem euler_extend (r N n : ℕ) (hr : 0 < r) (hN : n < N) :
    Agree n (euler r (N+1)) (euler r N) := by
  intro i hi
  simp [cf, euler, sum_range_succ, q, coeff_X_pow_mul',
    not_le.mpr (lt_of_le_of_lt hi (hN.trans_le (Nat.le_mul_of_pos_left N hr)))]

private theorem coeff_sub (i : ℕ) (f g : Series) : cf i (f - g) = cf i f - cf i g :=
  map_sub _ f g

/-- Shift the exponent by two. The boundary term vanishes through degree `n`. -/
private theorem euler_step (r N n : ℕ) (hr : 0 < r) (hN : n < N) :
    Agree n ((1-q^r) * euler r N) (euler (r+2) N) := by
  intro i hi
  rw [sub_mul, one_mul, ← euler_diff, coeff_sub, coeff_sub, ← euler_extend r N n hr hN i hi,
    ← euler_extend (r+2) N n (by omega) hN i hi, sub_sub_cancel]

private theorem euler_tail (r N n : ℕ) (hr : n < r) (hN : n < N) :
    Agree n (euler r N) 1 := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
  intro i hi
  have h : ∀ s, ¬r*(s+1) ≤ i := fun s =>
    not_le.mpr <| lt_of_le_of_lt hi (hr.trans_le (Nat.le_mul_of_pos_right r (Nat.succ_pos s)))
  simp [euler, cf, sum_range_succ', q, coeff_X_pow_mul', h, evenInv]

def oddInv (m : ℕ) : Series := ∏ i ∈ range m, geo (2*i+1)

private theorem even_odd_inv (m : ℕ) : evenInv m * oddInv m = invProd (2*m) := by
  induction m with
  | zero => simp [evenInv, oddInv, invProd]
  | succ m ih =>
    rw [Nat.mul_succ, invProd, prod_range_succ, prod_range_succ,
      ← invProd, ← ih, evenInv, oddInv, prod_range_succ, prod_range_succ, Nat.mul_succ]
    rw [← evenInv, ← oddInv, mul_assoc, mul_comm (geo _), ← mul_assoc, ← mul_assoc]

private theorem chain {n : ℕ} {f g u : Series} (h : Agree n f g) (h' : Agree n g u) :
    Agree n f u := fun i hi => (h i hi).trans (h' i hi)

private theorem euler_iter (m N n : ℕ) (hN : n < N) :
    Agree n (euler 1 N) (oddInv m * euler (2*m+1) N) := by
  induction m with
  | zero => simpa [oddInv] using Agree.refl (n:=n) (euler 1 N)
  | succ m ih =>
    refine chain ih ?_
    rw [oddInv, oddInv, prod_range_succ, mul_assoc, show 2*(m+1)+1=2*m+1+2 by omega]
    refine (Agree.refl _).mul ?_
    have ht := (Agree.refl (geo (2*m+1))).mul (euler_step (2*m+1) N n (by omega) hN)
    rwa [← mul_assoc, mul_comm (geo _), geo_mul (by omega), one_mul] at ht

/-- A finite Euler expansion for the odd reciprocal product. -/
private theorem euler_one (N n : ℕ) (hN : n < N) :
    Agree n (euler 1 N) (oddInv n) := by
  simpa only [mul_one] using chain (euler_iter n N n hN)
    ((Agree.refl _).mul (euler_tail (2*n+1) N n (by omega) hN))

private theorem euler_three (N n : ℕ) (hN : n < N) :
    Agree n (euler 3 N) ((1-q) * oddInv n) := by
  have hs : Agree n ((1-q) * euler 1 N) (euler 3 N) := by
    simpa only [pow_one] using euler_step 1 N n (by omega) hN
  exact chain (fun i hi => (hs i hi).symm) ((Agree.refl _).mul (euler_one N n hN))

private theorem stable (w : ℕ → Series) (n m : ℕ) (hm : n ≤ m)
    (hw : ∀ j, n ≤ j → Agree n (w j) 1) :
    Agree n (∏ j ∈ range m, w j) (∏ j ∈ range n, w j) := by
  induction m, hm using Nat.le_induction with
  | base => exact Agree.refl _
  | succ m hm ih =>
    rw [prod_range_succ]
    simpa only [mul_one] using ih.mul (hw m hm)

private theorem plus_stable (n m : ℕ) (hm : n ≤ m) :
    Agree n (plusProd m) (plusProd n) := by
  refine stable (fun j => 1 + q^(j+1)) n m hm ?_
  intro j hj i hi
  simp [cf, q, coeff_X_pow, show i ≠ j+1 by omega]

private theorem inv_stable (n m : ℕ) (hm : n ≤ m) :
    Agree n (invProd m) (invProd n) :=
  stable (fun j => geo (j+1)) n m hm fun _ hj => geo_one (by omega)

private theorem even_stable (n m : ℕ) (hm : n ≤ m) :
    Agree n (evenInv m) (evenInv n) :=
  stable (fun j => geo (2*(j+1))) n m hm fun _ hj => geo_one (by omega)

private theorem prod_P (n : ℕ) : Agree n (plusProd n * invProd (2*n)) P := by
  intro i hi
  simpa only [cf, P, coeff_mk, pbar] using
    ((plus_stable i n hi).mul (inv_stable i (2*n) (by omega))) i le_rfl

private theorem row_stable (h n s : ℕ) (hh : n < h) :
    Agree n (U h s) (plusProd n * evenInv n * (q^(3*s) * evenInv s)) := by
  rw [U, mul_assoc (q^(3*s)), mul_comm (q^(3*s)), mul_assoc]
  exact ((plus_stable n _ (by omega)).mul (even_stable n _ (by omega))).mul (Agree.refl _)

private theorem rows_stable (h N n : ℕ) (hh : n < h) :
    Agree n (Y h N) (plusProd n * evenInv n * euler 3 N) := by
  intro i hi
  rw [Y, euler, mul_sum, cf, cf, map_sum, map_sum]
  exact sum_congr rfl fun s _ => row_stable h n s hh i hi

end Limit

open Limit in
/-- Stabilization through degree `n` once both cutoffs exceed `n`. -/
theorem Y_limit (h N n : ℕ) (hh : n < h) (hN : n < N) :
    Agree n (Y h N) ((1-q)*P) := by
  refine chain (rows_stable h N n hh) (chain ((Agree.refl _).mul (euler_three N n hN)) ?_)
  rw [mul_left_comm, mul_assoc (plusProd n), even_odd_inv]
  exact (Agree.refl _).mul (prod_P n)

end
end ACKO
