import QProof.TailRational
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace DK72
open Real Set MeasureTheory QProof.Tail
open scoped Interval
noncomputable section

variable {φ : ℝ → ℝ} {N L A B c : ℝ} {k : ℕ}

private lemma zex {a b : ℝ} (ha : 0 < a) (hb : a ≤ b) : (0:ℝ) ∉ [[a,b]] :=
  fun h => ha.not_ge (show a ≤ 0 from ((uIcc_of_le hb) ▸ h : (0:ℝ) ∈ Icc a b).1)

private lemma int_z {a b : ℝ} (ha : 0 < a) (hb : a ≤ b) (hk : 0 < k) :
    (∫ x in a..b, x ^ (-(k:ℤ)-1)) ≤ (a^k)⁻¹ / (k:ℝ) := by
  have hz := zex ha hb
  rw [integral_zpow (Or.inr ⟨by omega, hz⟩)]
  simp only [sub_add_cancel,zpow_neg,zpow_natCast,Int.cast_sub,Int.cast_neg,Int.cast_natCast,
    Int.cast_one,div_neg,← neg_div,neg_sub]
  exact div_le_div_of_nonneg_right (sub_le_self _ (inv_nonneg.mpr (pow_nonneg
    (ha.le.trans hb) _))) (Nat.cast_nonneg k)

private lemma power_id {x : ℝ} (hx : 0 < x) (N c : ℝ) (k : ℕ) :
    x^2 * (c/(N*x))^(k+3) = (c/N)^(k+3) * x^(-(k:ℤ)-1) := by
  rw [← div_div, div_pow, show -(k:ℤ)-1 = -↑(k+1) by omega, zpow_neg, zpow_natCast,
    show x^(k+3) = x^(k+1)*x^2 from pow_add x (k+1) 2]
  field_simp

private lemma scale_id (hN : 0 < N) (hA : 0 < A) (c : ℝ) (k : ℕ) :
    N^3 * ((c/N)^(k+3) * (((A/N)^k)⁻¹ / k)) =
      A^3 * (c/A)^(k+3) / k := by
  rw [div_pow, div_pow, div_pow, pow_add N, pow_add A]
  field_simp


private lemma trig_bound (x : ℝ) : 4 * sin (x/2)^2 ≤ x^2 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_sin_le_abs (x:=x/2)) 2
  rw [sq_abs, sq_abs] at h
  linarith

private lemma int_piece (hN : 0 < N) (hA : 0 < A) (hc : 0 ≤ c) (hk : 0 < k)
    (hb : A/N ≤ B) (hφ : Continuous φ)
    (h : ∀ x ∈ Icc (A/N) B, 0 ≤ φ x ∧ φ x ≤ c/(N*x)) :
    N^3 * (∫ x in (A/N)..B, 4 * sin (x/2)^2 * φ x^(k+3)) ≤
    A^3 * (c/A)^(k+3) / k := by
  have ha : 0 < A/N := div_pos hA hN
  have ha' : 0 ≤ (c/N)^(k+3) := by positivity
  have hh : ∀ x ∈ Icc (A/N) B, 4 * sin (x/2)^2 * φ x^(k+3) ≤
      (c/N)^(k+3) * x^(-(k:ℤ)-1) :=
    fun x hx => (mul_le_mul (trig_bound x)
      (pow_le_pow_left₀ (h x hx).1 (h x hx).2 _) (pow_nonneg (h x hx).1 _)
      (sq_nonneg x)).trans_eq (power_id (lt_of_lt_of_le ha hx.1) N c k)
  have hI := intervalIntegral.integral_mono_on (μ := volume) hb
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    ((intervalIntegral.intervalIntegrable_zpow (Or.inr (zex ha hb))).const_mul _)
    hh
  rw [intervalIntegral.integral_const_mul] at hI
  exact (mul_le_mul_of_nonneg_left (hI.trans
    (mul_le_mul_of_nonneg_left (int_z ha hb hk) ha')) (pow_nonneg hN.le 3)).trans_eq
      (scale_id hN hA c k)

private lemma near_sin (hN : 100 ≤ N) {x : ℝ} (hx : 0 < x) (hu : x ≤ 8*π/N) :
    x / (21/10) ≤ sin (x/2) := by
  have hh : x/2 ≤ 1/4 := by
    have h := (le_div_iff₀ (by linarith : 0 < N)).mp hu
    linarith [pi_lt_d2, mul_le_mul_of_nonneg_left hN hx.le]
  have hp : 0 < x/2 := by positivity
  have h := sin_gt_sub_cube hp (by linarith)
  have hs := pow_le_pow_left₀ hp.le hh 2
  linarith [mul_le_mul_of_nonneg_left hs hp.le]

private lemma far_sin {x : ℝ} (hx : 0 < x) (hu : x ≤ π) :
    x/π ≤ sin (x/2) := by
  have h := mul_le_sin (by positivity : 0 ≤ x/2) (by linarith)
  exact le_trans (le_of_eq (by ring)) h

private lemma geom_aux (hN : 0 < N) {x : ℝ} (hx : 0 < x) (hc : 0 < c)
    (hs : x/c ≤ sin (x/2)) (hf : φ x ≤ 1/(N*sin (x/2))) :
    φ x ≤ c / (N*x) := by
  have hsin : 0 < sin (x/2) := lt_of_lt_of_le (by positivity) hs
  refine hf.trans ((div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_)
  linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ hc).mp hs) hN.le]

private lemma cube_π : π^3 ≤ 32 :=
  (pow_le_pow_left₀ pi_pos.le pi_lt_d2.le 3).trans (by norm_num)

private lemma int_large (hN : 100 ≤ N) (hL : 3 ≤ L) (hL' : L ≤ 11/2)
    (hφ : Continuous φ)
    (h : ∀ x ∈ Ioc 0 π, 0 ≤ φ x ∧ φ x ≤ 1/(N*sin (x/2))) (hk : 0 < k) :
    N^3 * (∫ x in (L/N)..π, 4 * sin (x/2)^2 * φ x^(k+3)) ≤
    (L^3 * ((21/10)/L)^(k+3) + 16384 * (1/8:ℝ)^(k+3)) / k := by
  have h0 : 0 < N := by linarith
  have hA : 0 < L := by linarith
  have hB : 0 < 8*π := by positivity
  have hAB : L/N ≤ 8*π/N :=
    div_le_div_of_nonneg_right (by linarith [pi_gt_three]) h0.le
  have hBP : 8*π/N ≤ π :=
    (div_le_iff₀ h0).mpr (by linarith [mul_le_mul_of_nonneg_left hN pi_pos.le, pi_pos])
  have g := int_piece (φ:=φ) h0 hA (by norm_num : 0 ≤ (21/10:ℝ)) hk hAB hφ
    (fun x hx =>
      have hx0 := lt_of_lt_of_le (div_pos hA h0) hx.1
      have hx' := h x ⟨hx0,hx.2.trans hBP⟩
      ⟨hx'.1, geom_aux h0 hx0 (by norm_num) (near_sin hN hx0 hx.2) hx'.2⟩)
  have f := int_piece (φ:=φ) h0 hB pi_pos.le hk hBP hφ
    (fun x hx =>
      have hx0 := lt_of_lt_of_le (div_pos hB h0) hx.1
      have hx' := h x ⟨hx0,hx.2⟩
      ⟨hx'.1, geom_aux h0 hx0 pi_pos (far_sin hx0 hx.2) hx'.2⟩)
  have hπ : (8*π)^3 ≤ 16384 := by linarith [cube_π]
  have hdiv : π / (8*π) = 1/8 := by field_simp
  have hi (a b : ℝ) : IntervalIntegrable (fun x => 4 * sin (x/2)^2 * φ x^(k+3)) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ (8*π/N)) (hi _ _),
    mul_add, add_div]
  rw [hdiv] at f
  exact add_le_add g (f.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hπ (by positivity)) (Nat.cast_nonneg k)))

variable {m n w : ℕ}

private lemma limits (m : ℕ) :
    3 ≤ (l₂ m:ℝ)/2 ∧ (l₂ m:ℝ)/2 ≤ 11/2 := by
  unfold l₂
  split <;> norm_num

theorem tail_integral_large (m : ℕ) (hn : 100 ≤ n) (hc : Continuous φ)
    (hφ : ∀ x ∈ Ioc 0 π, 0 ≤ φ x ∧ φ x ≤ 1/((n:ℝ)*sin (x/2))) (hw : 4 ≤ w) :
    (n:ℝ)^3 * (∫ x in ((l₂ m:ℝ)/2)/(n:ℝ)..π, 4 * sin (x/2)^2 * φ x^w) ≤
      (Tq m n w : ℝ) := by
  have h := int_large (by exact_mod_cast hn : (100:ℝ) ≤ n)
    (limits m).1 (limits m).2 hc hφ (show 0 < w-3 by omega)
  rw [Tq_large m n w hw]
  push_cast
  have hx : 21 / 10 / ((l₂ m:ℝ)/2) = 21/(5*(l₂ m:ℝ)) := by
    unfold l₂
    split <;> norm_num
  simpa only [Nat.sub_add_cancel (show 3 ≤ w by omega), hx] using h


private lemma singe {x : ℝ} (hx : 0 < x) (hu : x ≤ π) : 0 < sin (x/2) :=
  sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])

private lemma int_zero (hN : 0 < N) (ha : 0 < A) (hb : A ≤ π) (φ : ℝ → ℝ) :
    N^3 * (∫ x in A..π, 4 * sin (x/2)^2 * φ x^0) ≤ 7*N^3 := by
  simp only [pow_zero, mul_one]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (fun u => sin u ^ 2) (by norm_num : (2:ℝ) ≠ 0),
    integral_sin_sq, smul_eq_mul, cos_pi_div_two]
  have he := mul_le_mul_of_nonneg_left (cos_le_one (A/2)) (singe ha hb).le
  have hv := Real.sin_lt (by positivity : 0 < A/2)
  rw [mul_comm 7]
  exact mul_le_mul_of_nonneg_left (by linarith [pi_lt_d2]) (pow_nonneg hN.le 3)

private lemma int_one (hN : 0 < N) (ha : 0 < A) (hb : A ≤ π) (hc : Continuous φ)
    (hφ : ∀ x ∈ Ioc 0 π, 0 ≤ φ x ∧ φ x ≤ 1/(N*sin (x/2))) :
    N^3 * (∫ x in A..π, 4 * sin (x/2)^2 * φ x^1) ≤ 8*N^2 := by
  have hcmp (x : ℝ) (hx : x ∈ Icc A π) :
      4 * sin (x/2)^2 * φ x^1 ≤ 4/N * sin (x/2) :=
    have h0 := ha.trans_le hx.1
    have hs := singe h0 hx.2
    calc
      _ ≤ 4 * sin (x/2)^2 * (1 / (N*sin (x/2))) :=
        mul_le_mul_of_nonneg_left (by simpa only [pow_one] using (hφ x ⟨h0,hx.2⟩).2)
          (by positivity)
      _ = _ := by field_simp
  have hh := intervalIntegral.integral_mono_on (μ:=volume) hb
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) hcmp
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div sin (by norm_num : (2:ℝ) ≠ 0),
    integral_sin, smul_eq_mul, cos_pi_div_two, sub_zero] at hh
  have he : 2 * cos (A/2) ≤ 2 := by linarith [cos_le_one (A/2)]
  exact (mul_le_mul_of_nonneg_left (hh.trans
    (mul_le_mul_of_nonneg_left he (by positivity))) (pow_nonneg hN.le 3)).trans_eq
      (by field_simp; norm_num)

private lemma int_two (hN : 0 < N) (ha : 0 < A) (hb : A ≤ π) (hc : Continuous φ)
    (hφ : ∀ x ∈ Ioc 0 π, 0 ≤ φ x ∧ φ x ≤ 1/(N*sin (x/2))) :
    N^3 * (∫ x in A..π, 4 * sin (x/2)^2 * φ x^2) ≤ 13*N := by
  have hcmp (x : ℝ) (hx : x ∈ Icc A π) :
      4 * sin (x/2)^2 * φ x^2 ≤ 4/N^2 :=
    have h0 := ha.trans_le hx.1
    have hs := singe h0 hx.2
    have h := hφ x ⟨h0,hx.2⟩
    calc
      _ ≤ 4 * sin (x/2)^2 * (1 / (N*sin (x/2)))^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.1 h.2 _) (by positivity)
      _ = _ := by field_simp
  have hh := intervalIntegral.integral_mono_on (μ:=volume) hb
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable continuous_const _ _) hcmp
  rw [intervalIntegral.integral_const, smul_eq_mul] at hh
  refine (mul_le_mul_of_nonneg_left hh (pow_nonneg hN.le 3)).trans ?_
  field_simp
  linarith [pi_lt_d2]

private lemma log_bound (hN : 100 ≤ N) (hL : 3 ≤ L) :
    log (π/(L/N)) ≤ N/16 := by
  have h0 : 0 < N := by linarith
  have hA : 0 < L := by linarith
  have e : π / (L/N) ≤ 2^8 * (N/100) := by
    rw [div_div_eq_mul_div, div_le_iff₀ hA]
    linarith [mul_le_mul_of_nonneg_right pi_lt_d2.le h0.le, mul_le_mul_of_nonneg_left hL h0.le]
  have h := log_le_log (by positivity) e
  rw [log_mul (by positivity) (by positivity), log_pow] at h
  linarith [log_le_sub_one_of_pos (show 0 < N/100 by positivity), log_two_lt_d9]

private lemma int_three (hN : 100 ≤ N) (hL : 3 ≤ L) (hb : L/N ≤ π)
    (hc : Continuous φ) (hφ : ∀ x ∈ Ioc 0 π, 0 ≤ φ x ∧ φ x ≤ 1/(N*sin (x/2))) :
    N^3 * (∫ x in (L/N)..π, 4 * sin (x/2)^2 * φ x^3) ≤ 2*N := by
  have h0 : 0 < N := by linarith
  have ha : 0 < L/N := div_pos (by linarith) h0
  have hcmp (x : ℝ) (hx : x ∈ Icc (L/N) π) :
      4 * sin (x/2)^2 * φ x^3 ≤ (π/N)^3 * (1/x) :=
    have hx0 := ha.trans_le hx.1
    have h := hφ x ⟨hx0,hx.2⟩
    have hv := geom_aux h0 hx0 pi_pos (far_sin hx0 hx.2) h.2
    calc
      _ ≤ x^2 * (π/(N*x))^3 :=
        mul_le_mul (trig_bound x) (pow_le_pow_left₀ h.1 hv _) (pow_nonneg h.1 _) (sq_nonneg x)
      _ = _ := by field_simp
  have hh := intervalIntegral.integral_mono_on (μ:=volume) hb
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    ((intervalIntegral.intervalIntegrable_one_div (f:=fun x => x) (fun x hx =>
      ne_of_mem_of_not_mem hx (zex ha hb)) continuousOn_id).const_mul _) hcmp
  rw [intervalIntegral.integral_const_mul, integral_one_div_of_pos ha pi_pos] at hh
  calc
    _ ≤ N^3 * ((π/N)^3 * log (π/(L/N))) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = π^3 * log (π/(L/N)) := by field_simp
    _ ≤ π^3 * (N/16) := mul_le_mul_of_nonneg_left (log_bound hN hL) (by positivity)
    _ ≤ 32 * (N/16) := mul_le_mul_of_nonneg_right cube_π (by positivity)
    _ = _ := by ring

/-- All Fourier minor-arc estimates, in the normalization and exact
constants of the rational certificate. -/
theorem tail_integral (m w : ℕ) (hn : 100 ≤ n) (hc : Continuous φ)
    (hφ : ∀ x ∈ Ioc 0 π, 0 ≤ φ x ∧ φ x ≤ 1/((n:ℝ)*sin (x/2))) :
    (n:ℝ)^3 * (∫ x in ((l₂ m:ℝ)/2)/(n:ℝ)..π, 4 * sin (x/2)^2 * φ x^w) ≤
      (Tq m n w : ℝ) := by
  have hn' : (100:ℝ) ≤ n := by exact_mod_cast hn
  have h0 : 0 < (n:ℝ) := by linarith
  have hL := limits m
  have ha : 0 < (l₂ m:ℝ)/2/(n:ℝ) := div_pos (by linarith [hL.1]) h0
  have hb : (l₂ m:ℝ)/2/(n:ℝ) ≤ π :=
    (div_le_iff₀ h0).mpr (by linarith [hL.2, mul_le_mul_of_nonneg_left hn' pi_pos.le, pi_gt_three])
  have ht := Tq_small m n
  by_cases hw : 4 ≤ w
  · exact tail_integral_large m hn hc hφ hw
  obtain rfl|rfl|rfl|rfl : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by omega
  · rw [ht.1]
    exact_mod_cast int_zero h0 ha hb φ
  · rw [ht.2.1]
    exact_mod_cast int_one h0 ha hb hc hφ
  · rw [ht.2.2.1]
    exact_mod_cast int_two h0 ha hb hc hφ
  · rw [ht.2.2.2]
    exact_mod_cast int_three hn' hL.1 hb hc hφ

end
end DK72

