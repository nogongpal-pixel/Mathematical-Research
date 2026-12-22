import Base

/-! Lower bounds for the two fixed-hook coefficients. -/

noncomputable section
open Finset
namespace Hook

private theorem offsets_next (M : ℕ) (S : Finset ℕ) (s a : ℕ) :
    (offsets M S s (a+1)).length = (offsets M S s a).length +
      if (s + (M-1)*(a+1)) % M ∈ S then 1 else 0 := by
  unfold offsets
  rw [List.range_succ, List.filter_append, List.length_append]
  by_cases h : (s + (M-1)*(a+1)) % M ∈ S <;> simp [h]

private theorem offsets_period (M : ℕ) (S : Finset ℕ) (s a : ℕ) :
    (offsets M S s (a+M)).length =
      (offsets M S s a).length + (offsets M S s M).length := by
  induction a with
  | zero => simp [offsets]
  | succ a ih =>
    have hm : (s + (M-1)*(a+M+1)) % M = (s + (M-1)*(a+1)) % M := by
      rw [show s + (M-1)*(a+M+1) = s + (M-1)*(a+1) + (M-1)*M by ring,
        Nat.add_mul_mod_self_right]
    rw [show a.succ + M = a+M+1 by omega, offsets_next, ih, offsets_next M S s a, hm]
    omega

private def totalOffsets (M : ℕ) (S : Finset ℕ) (a : ℕ) : ℕ :=
  ∑ s ∈ S, (offsets M S s a).length

private theorem off_bound (M : ℕ) (S : Finset ℕ) (hM : 0 < M)
    (hf : ∀ a ∈ range (M+1), M * totalOffsets M S a ≤ S.card^2 * a) (a : ℕ) :
    M * totalOffsets M S a ≤ S.card^2 * a := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases ha : a < M
    · exact hf a (mem_range.mpr (by omega))
    · let b := a - M
      have h1 : b < a := by unfold b; omega
      have h2 : a = b + M := by unfold b; omega
      have hsum : totalOffsets M S (b+M) = totalOffsets M S b + totalOffsets M S M := by
        unfold totalOffsets
        simp_rw [offsets_period M S _ b, sum_add_distrib]
      rw [h2, hsum, mul_add, mul_add]
      exact Nat.add_le_add (ih b h1) (hf M (mem_range.mpr (by omega)))

private theorem tangent_recip (x y : ℝ) (hx : 0 < x) :
    2 * y - x ≤ (1 / x) * y^2 := by
  apply le_of_mul_le_mul_left _ hx
  rw [← mul_assoc, mul_one_div_cancel hx.ne', one_mul]
  nlinarith only [sq_nonneg (x - y)]

private theorem arm_lower (M : ℕ) (S : Finset ℕ) (hM : 0 < M)
    (a t : ℕ) (ha : a < t) (y : ℝ)
    (hf : M * totalOffsets M S a ≤ S.card^2 * a) :
    (S.card : ℝ) * (2*y - (M:ℝ)*(t - (a:ℝ))) - (S.card:ℝ)^2*a ≤
    (∑ s ∈ S, 1 / ((M:ℝ) * ((t-a:ℕ) + ((offsets M S s a).length : ℝ)))) * y^2 := by
  have hu : (M:ℝ) * (∑ s ∈ S, ((offsets M S s a).length : ℝ)) ≤
      (S.card:ℝ)^2*a := by
    unfold totalOffsets at hf
    exact_mod_cast hf
  rw [sum_mul]
  calc
    _ ≤ ∑ s ∈ S, (2*y - (M:ℝ)*(t - (a:ℝ)) - (M:ℝ)*(offsets M S s a).length) := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
      exact sub_le_sub_left hu _
    _ ≤ _ := by
      refine sum_le_sum fun s _ => ?_
      have h := tangent_recip
        ((M:ℝ) * ((t-a:ℕ) + ((offsets M S s a).length : ℝ))) y
        (by have h' := Nat.sub_pos_of_lt ha; positivity)
      rw [Nat.cast_sub ha.le] at h ⊢
      linarith only [h]

private theorem range_sum_real (t : ℕ) :
    (∑ a ∈ range t, (a:ℝ)) = t * ((t:ℝ)-1)/2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    ring

private theorem coeff_lower (M : ℕ) (S : Finset ℕ) (t : ℕ) (hM : 0 < M)
    (hf : ∀ a ∈ range (M+1), M * totalOffsets M S a ≤ S.card^2 * a)
    (y C : ℝ) (hy : 0 < y)
    (hc : C * y^2 ≤ (S.card:ℝ) * ((t:ℝ) * (2*y) -
        (M:ℝ) * ((t:ℝ) * t - t * ((t:ℝ)-1)/2)) -
        (S.card:ℝ)^2 * (t * ((t:ℝ)-1)/2)) :
    C ≤ coeff M S t := by
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hy)
  unfold coeff
  rw [sum_mul]
  refine le_trans ?_ (sum_le_sum fun a ha =>
      arm_lower M S hM a t (mem_range.mp ha) y (off_bound M S hM hf a))
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, sum_const, ← mul_sum,
    sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul,
    range_sum_real]
  exact hc

theorem coeff_five (t : ℕ) (ht : 3 ≤ t) : (1:ℝ)/2 ≤ coeff 5 {1,4} t := by
  have ht' : (3:ℝ) ≤ t := by exact_mod_cast ht
  apply coeff_lower 5 {1,4} t (by decide) (by decide) (4*t) _ (by linarith)
  norm_num
  nlinarith

theorem coeff_eight (t : ℕ) (ht : 3 ≤ t) : (9:ℝ)/19 ≤ coeff 8 {1,5,6} t := by
  have ht' : (3:ℝ) ≤ t := by exact_mod_cast ht
  apply coeff_lower 8 {1,5,6} t (by decide) (by decide) (19*(t:ℝ)/3) _ (by linarith)
  norm_num
  nlinarith

end Hook
