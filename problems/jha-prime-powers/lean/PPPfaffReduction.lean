import PPPfaffBernoulli
import PPQuarter

namespace Four.Tower.PrimePower.Pfaff
open Finset
variable {p : ℕ} [hp : Fact p.Prime]

theorem reduction_pow {x : R p} {q : ℚ} (h : Reduced p q x) (n : ℕ) : Reduced p (q^n) (x^n) := by
  induction n with
  | zero => simpa using redOne (p:=p)
  | succ n ih => simpa only [pow_succ] using reduced_mul ih h

theorem Qred (h5 : 5 < p) (k : ℤ) : Reduced p (Centre.Q p k) (halfProd p (p/2) k) := by
  have inv := invDen (p:=p) 4 (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have H := Centre.Ek_res (p:=p) (n:=p/2) (by omega) (reduced_mul (Short.red_int k) inv)
  unfold Centre.Q halfProd
  convert H using 1
  · congr 1
    ring
  · apply prod_congr rfl
    intro i _
    unfold slot
    push_cast
    ring

omit hp in
theorem half_unit (n : ℕ) (k : ℤ) : IsUnit (halfProd p n k) := by
  induction n with
  | zero => simp [halfProd]
  | succ n ih =>
    unfold halfProd
    rw [prod_range_succ]
    apply ih.mul
    apply IsNilpotent.isUnit_one_add
    exact ⟨4,by rw [mul_pow,mul_pow,p_four_zero,mul_zero,zero_mul]⟩

theorem branch_reduced (b : Bool) (h5 : 5 < p) :
    Reduced p (pNum b (Centre.Q p) / pDen b (Centre.Q p)) (branch p b) := by
  let D := halfProd p (p/2)
  have hn : Reduced p (pNum b (Centre.Q p)) (pNum b D) := by
    cases b <;> simp [pNum] <;> repeat' first | apply reduced_mul | apply reduction_pow | apply Qred h5
  have hd : Reduced p (pDen b (Centre.Q p)) (pDen b D) := by
    cases b <;> simp [pDen] <;> repeat' first | apply reduced_mul | apply reduction_pow | apply Qred h5
  have du : IsUnit (pDen b D) := by
    cases b <;> simp [pDen,D,half_unit]
  have h := reduced_mul hn (Short.red_inv hd du)
  have he : pNum b D * (pDen b D)⁻¹ = branch p b := by
    have H : pNum b D = pDen b D * branch p b := closed_product_moment b (p/2)
    rw [H,mul_right_comm,ZMod.mul_inv_of_unit _ du,one_mul]
  rw [he] at h
  simpa only [div_eq_mul_inv] using h

end Four.Tower.PrimePower.Pfaff
