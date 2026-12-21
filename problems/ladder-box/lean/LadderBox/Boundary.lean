import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Finite differences of the ladder integrand

This file proves the pointwise estimate from section 3 of the ladder note.
The input `F J` is the value of the logarithmic sum with only gaps in `J`
switched on. The two input bounds on `F` are explicit.
-/

namespace LadderBox

open Finset

variable {ι : Type*}

/-- The mixed difference at a zero corner of the gap cube. -/
noncomputable def gapDelta (f : Finset ι → ℂ) (S : Finset ι) : ℂ :=
  ∑ J ∈ S.powerset, (-1 : ℂ) ^ (S.card - J.card) * f J

/-- Combining separate one-gap estimates by raising both sides to `S.card`.
The exponent is shared equally among all active variables. -/
theorem active_geometric_mean {S : Finset ι} (hS : S.Nonempty)
    {y : ι → ℝ} (hy : ∀ j ∈ S, 0 ≤ y j)
    {A C η : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (h : ∀ j ∈ S, A ≤ C * y j ^ η) :
    A ≤ C * ∏ j ∈ S, y j ^ (η / S.card) := by
  refine le_of_pow_le_pow_left₀ (card_pos.mpr hS).ne'
    (mul_nonneg hC (prod_nonneg fun j hj => Real.rpow_nonneg (hy j hj) _)) ?_
  calc
    _ = ∏ _j ∈ S, A := (prod_const _).symm
    _ ≤ ∏ j ∈ S, C * y j ^ η := prod_le_prod (fun _ _ => hA) h
    _ = _ := by
      rw [prod_mul_distrib, prod_const, mul_pow, ← prod_pow]
      exact congrArg (C ^ S.card * ·) (prod_congr rfl fun j hj =>
        (congrArg (fun t : ℝ => y j ^ t)
          (div_mul_cancel₀ η (Nat.cast_ne_zero.mpr (card_pos.mpr hS).ne')).symm).trans
            (Real.rpow_mul_natCast (hy j hj) _ _))

variable [DecidableEq ι]

/-- Pair subsets differing at one gap before taking absolute values. -/
theorem gapDelta_insert (f : Finset ι → ℂ) {j : ι} {S : Finset ι} (hj : j ∉ S) :
    gapDelta f (insert j S) = gapDelta (fun J => f (insert j J) - f J) S := by
  simp only [gapDelta, sum_powerset_insert hj, ← sum_add_distrib]
  exact sum_congr rfl fun J hJ => by
    rw [card_insert_of_notMem hj, card_insert_of_notMem (notMem_mono (mem_powerset.mp hJ) hj),
      Nat.succ_sub_succ_eq_sub, Nat.succ_sub (card_le_card (mem_powerset.mp hJ)),
      pow_succ, mul_neg_one, neg_mul, add_comm, mul_sub, sub_eq_add_neg]

/-- Exact decomposition into active supports, including the empty corner. -/
theorem sum_gapDelta (S : Finset ι) :
    ∀ f : Finset ι → ℂ, ∑ J ∈ S.powerset, gapDelta f J = f S :=
  Finset.induction_on S (fun f => by simp [gapDelta]) fun j s hj ih f =>
    calc
      _ = (∑ J ∈ s.powerset, gapDelta f J) + ∑ J ∈ s.powerset, gapDelta f (insert j J) :=
        sum_powerset_insert hj _
      _ = f s + ∑ J ∈ s.powerset, gapDelta (fun T => f (insert j T) - f T) J :=
        congrArg₂ (· + ·) (ih f) (sum_congr rfl fun J hJ =>
          gapDelta_insert f (notMem_mono (mem_powerset.mp hJ) hj))
      _ = _ := by rw [ih, add_sub_cancel]

/-- One uniform increment bound controls the whole mixed difference. -/
theorem norm_gapDelta_le {f : Finset ι → ℂ} {S : Finset ι} {j : ι}
    (hj : j ∈ S) {M : ℝ}
    (h : ∀ J ⊆ S.erase j, ‖f (insert j J) - f J‖ ≤ M) :
    ‖gapDelta f S‖ ≤ 2 ^ (S.card - 1) * M :=
  let T := S.erase j
  let u := fun J : Finset ι => (-1 : ℂ) ^ (T.card - J.card) * (f (insert j J) - f J)
  calc
    _ = ‖∑ J ∈ T.powerset, u J‖ :=
      congrArg norm ((congrArg (gapDelta f) (insert_erase hj).symm).trans
        (gapDelta_insert f (notMem_erase j S)))
    _ ≤ ∑ J ∈ T.powerset, ‖u J‖ := norm_sum_le _ _
    _ ≤ T.powerset.card • M :=
      sum_le_card_nsmul _ _ _ fun J hJ => by
        simpa [u, norm_mul, norm_pow] using h J (mem_powerset.mp hJ)
    _ = _ := by simp [T, nsmul_eq_mul, card_erase_of_mem hj]

/-- Active support estimate from per-coordinate Hölder bounds. -/
theorem gapDelta_holder {S : Finset ι} (hS : S.Nonempty)
    {f : Finset ι → ℂ} {y : ι → ℝ} (hy : ∀ j ∈ S, 0 ≤ y j)
    {C η : ℝ} (hC : 0 ≤ C)
    (h : ∀ j ∈ S, ∀ J ⊆ S.erase j, ‖f (insert j J) - f J‖ ≤ C * y j ^ η) :
    ‖gapDelta f S‖ ≤ 2 ^ (S.card - 1) * C * ∏ j ∈ S, y j ^ (η / S.card) :=
  active_geometric_mean hS hy (norm_nonneg _) (mul_nonneg (by positivity) hC)
    fun j hj => (norm_gapDelta_le hj (h j hj)).trans_eq (mul_assoc _ _ _).symm

/-- Explicit Hölder constant for a logarithmic increment. -/
theorem log_one_add_le_rpow {t η : ℝ} (ht : 0 ≤ t) (hη : 0 < η) (hη' : η ≤ 1) :
    Real.log (1 + t) ≤ t ^ η / η :=
  have hp := add_pos_of_pos_of_nonneg zero_lt_one ht
  (le_div_iff₀ hη).mpr <| calc
    _ = Real.log ((1 + t) ^ η) := by rw [Real.log_rpow hp, mul_comm]
    _ ≤ (1 + t) ^ η - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hp _)
    _ ≤ t ^ η := sub_le_iff_le_add.mpr (by
      simpa [add_comm (t ^ η) 1] using Real.rpow_add_le_add_rpow zero_le_one ht hη.le hη')

/-- Complex exponential along a nonnegative real ray. The exponential
majorant uses the larger endpoint, with no extra growth in the increment. -/
theorem norm_exp_ray_sub_le (z : ℂ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ‖Complex.exp (z * b) - Complex.exp (z * a)‖ ≤
      ‖z‖ * (b - a) * Real.exp (‖z‖ * b) :=
  let u := z * (a : ℂ)
  let v := z * ((b - a : ℝ) : ℂ)
  have hv : ‖Complex.exp v - 1‖ ≤ ‖v‖ * Real.exp ‖v‖ := by
    simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp v 1
  have huv : z * ↑b = v + u := by simp [v, u, ← mul_add]
  calc
    _ = ‖Complex.exp v - 1‖ * ‖Complex.exp u‖ := by
      rw [huv, Complex.exp_add, ← norm_mul, sub_mul, one_mul]
    _ ≤ ‖v‖ * Real.exp ‖v‖ * Real.exp ‖u‖ :=
      mul_le_mul hv (Complex.norm_exp_le_exp_norm _) (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add, show ‖v‖ = ‖z‖ * (b - a) by
            simp only [v, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (sub_nonneg.mpr hab)],
          show ‖u‖ = ‖z‖ * a by
            simp only [u, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha],
          ← mul_add, sub_add_cancel]

/-- The pointwise active-support bound of section 3 for complex `q`.
Here `hF` bounds the logarithmic sum on all corners and `hstep` bounds
its change when turning on one gap. The explicit constant is
`2^(|S|-1) * 2*n/η`, uniformly bounded in terms of `n, η` if `|S| ≤ 2*n`. -/
theorem gapDelta_exp_le (n : ℕ) (q : ℂ) {S : Finset ι} (hS : S.Nonempty)
    {K η : ℝ} (hK : 0 ≤ K) (hη : 0 < η) (hη' : η ≤ 1)
    {y : ι → ℝ} (hy : ∀ j ∈ S, 0 ≤ y j)
    {F : Finset ι → ℝ} (hF : ∀ J ⊆ S, 0 ≤ F J ∧ F J ≤ n * Real.log (1 + K))
    (hstep : ∀ j ∈ S, ∀ J ⊆ S.erase j,
      F J ≤ F (insert j J) ∧ F (insert j J) - F J ≤ n * Real.log (1 + K * y j)) :
    ‖gapDelta (fun J => Complex.exp (-2 * q * F J)) S‖ ≤
      2 ^ (S.card - 1) * (2 * n / η * ‖q‖ * (1 + K) ^ (2 * n * ‖q‖ + η)) *
        ∏ j ∈ S, y j ^ (η / S.card) :=
  gapDelta_holder hS hy (by positivity) fun j hj J hJ =>
    have h0 := (hF J (hJ.trans (erase_subset _ _))).1
    have h1 := (hF _ (insert_subset hj (hJ.trans (erase_subset _ _)))).2
    have hinc := hstep j hj J hJ
    have hpow : Real.log (1 + K * y j) ≤ (1 + K) ^ η * y j ^ η / η :=
      calc
        _ ≤ (K * y j) ^ η / η := log_one_add_le_rpow (mul_nonneg hK (hy j hj)) hη hη'
        _ = K ^ η * y j ^ η / η := by rw [Real.mul_rpow hK (hy j hj)]
        _ ≤ _ := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hK (le_add_of_nonneg_left zero_le_one)
            hη.le) (Real.rpow_nonneg (hy j hj) _)) hη.le
    calc
      _ ≤ _ := norm_exp_ray_sub_le (-2 * q) h0 hinc.1
      _ ≤ ‖-2 * q‖ * (n * ((1 + K) ^ η * y j ^ η / η)) *
          Real.exp (‖-2 * q‖ * (n * Real.log (1 + K))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hinc.2.trans
          (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg n))) (norm_nonneg _))
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)))
          (Real.exp_pos _).le (by
            have := hy j hj
            positivity)
      _ = _ := by
        rw [norm_mul, norm_neg, Complex.norm_ofNat, Real.rpow_add (by positivity : 0 < 1 + K),
          Real.rpow_def_of_pos (by positivity : 0 < 1 + K) (2 * n * ‖q‖)]
        ring_nf

/-- Application to the sum of logarithms of the `n` ratios `P i J = Hᵢ/Dᵢ`.
It suffices that each ratio is between `1` and `1 + K` at every corner,
and increases by at most `K * y j` when gap `j` is turned on. -/
theorem gapDelta_log_sum_le {n : ℕ} (q : ℂ) {S : Finset ι} (hS : S.Nonempty)
    {K η : ℝ} (hK : 0 ≤ K) (hη : 0 < η) (hη' : η ≤ 1)
    {y : ι → ℝ} (hy : ∀ j ∈ S, 0 ≤ y j)
    {P : Fin n → Finset ι → ℝ}
    (hP : ∀ i, ∀ J ⊆ S, 1 ≤ P i J ∧ P i J ≤ 1 + K)
    (hinc : ∀ i, ∀ j ∈ S, ∀ J ⊆ S.erase j,
      P i J ≤ P i (insert j J) ∧ P i (insert j J) ≤ P i J + K * y j) :
    ‖gapDelta (fun J => Complex.exp (-2 * q * ((∑ i, Real.log (P i J) : ℝ) : ℂ))) S‖ ≤
      2 ^ (S.card - 1) * (2 * n / η * ‖q‖ * (1 + K) ^ (2 * n * ‖q‖ + η)) *
        ∏ j ∈ S, y j ^ (η / S.card) :=
  gapDelta_exp_le n q hS hK hη hη' hy (F := fun J => ∑ i, Real.log (P i J))
    (fun J hJ =>
      ⟨sum_nonneg fun i _ => Real.log_nonneg (hP i J hJ).1,
       calc
        _ ≤ ∑ _i : Fin n, Real.log (1 + K) := sum_le_sum fun i _ =>
          Real.log_le_log (zero_lt_one.trans_le (hP i J hJ).1) (hP i J hJ).2
        _ = _ := by simp [nsmul_eq_mul]⟩)
    fun j hj J hJ =>
      have h1 := fun i => (hP i J (hJ.trans (erase_subset _ _))).1
      have hp := fun i => zero_lt_one.trans_le (h1 i)
      ⟨sum_le_sum fun i _ => Real.log_le_log (hp i) (hinc i j hj J hJ).1,
       calc
        _ = ∑ i, (Real.log (P i (insert j J)) - Real.log (P i J)) := (sum_sub_distrib _ _).symm
        _ ≤ ∑ _i : Fin n, Real.log (1 + K * y j) := sum_le_sum fun i _ =>
          have h0 := mul_nonneg hK (hy j hj)
          have hi := hinc i j hj J hJ
          sub_le_iff_le_add.mpr <| calc
            _ ≤ Real.log ((1 + K * y j) * P i J) :=
              Real.log_le_log ((hp i).trans_le hi.1) (hi.2.trans (by
                simpa [add_mul] using add_le_add_right (le_mul_of_one_le_right h0 (h1 i)) (P i J)))
            _ = _ := Real.log_mul (add_pos_of_pos_of_nonneg zero_lt_one h0).ne' (hp i).ne'
        _ = _ := by simp [nsmul_eq_mul]⟩

end LadderBox
