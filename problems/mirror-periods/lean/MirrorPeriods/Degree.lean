module

public import MirrorPeriods.SplitExp

/-!
# The harmonic number of a row sum

If (1-U) F has degree zero for an additive grading and U has degree one,
then multiplying F by -log(1-U) multiplies its coefficient in degree s
by the harmonic number H_s. This identity also holds after projection.
-/

@[expose] public section
noncomputable section
open MvPowerSeries Finset
open scoped Classical
namespace MirrorPeriods.Lattice
open Variables

variable {α ι : Type} {F G U : QRing α} {ℓ : Exp α →+ ℕ} {n m : ℕ}

def Graded (ℓ : Exp α →+ ℕ) (n : ℕ) (F : QRing α) : Prop :=
  ∀ k, coeff k F ≠ 0 → ℓ k = n

theorem Graded.mul (hF : Graded ℓ n F) (hG : Graded ℓ m G) :
    Graded ℓ (n+m) (F*G) := by
  intro k hk
  rw [coeff_mul] at hk
  obtain ⟨p, hp, he⟩ := exists_ne_zero_of_sum_ne_zero hk
  rw [← mem_antidiagonal.mp hp, map_add, hF _ (left_ne_zero_of_mul he), hG _ (right_ne_zero_of_mul he)]

theorem Graded.pow (hU : Graded ℓ 1 U) (n : ℕ) : Graded ℓ n (U^n) := by
  induction n with
  | zero => simp [Graded, coeff_one]
  | succ n ih => simpa only [pow_succ] using ih.mul hU

theorem Graded.above (hG : Graded ℓ n G) (F : QRing α) (k : Exp α)
    (h : ℓ k < n) : coeff k (F*G) = 0 := by
  rw [coeff_mul]
  refine sum_eq_zero fun p hp => by_contra fun he => h.not_ge ?_
  simp [← mem_antidiagonal.mp hp, hG _ (right_ne_zero_of_mul he)]

theorem truncate_row (hU : Graded ℓ 1 U) (hF : Graded ℓ 0 ((1-U)*F))
    (k : Exp α) (n : ℕ) :
    coeff k (F*U^n) = if n ≤ ℓ k then coeff k F else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hn : n + 1 ≤ ℓ k
    · have h : coeff k ((1-U)*F*U^n) = 0 :=
        by_contra fun he => (Nat.ne_of_lt hn).symm (by simpa using hF.mul (hU.pow n) k he)
      rw [sub_mul, one_mul, sub_mul, mul_comm U F, mul_assoc, ← pow_succ', map_sub,
        sub_eq_zero, ih, ite_eq_left (Nat.le_of_succ_le hn)] at h
      exact h.symm.trans (ite_eq_left hn).symm
    · rw [ite_eq_right hn, (hU.pow _).above F k (not_le.mp hn)]

theorem sum_harmonic (a : ℚ) {s N : ℕ} (hs : s ≤ N) :
    (∑ n ∈ range (N+1), (if n ≤ s then a else 0) * (1 / (n:ℚ))) =
      a * harmonic s := by
  simp only [ite_mul, zero_mul, ← sum_filter]
  have he : (range (N+1)).filter (· ≤ s) = range (s+1) := by
    ext n
    simp [and_iff_right_of_imp fun h => le_trans h hs]
  simp [he, sum_range_succ', harmonic, mul_sum]

theorem harmonic_insert (hU : Graded ℓ 1 U) (hF : Graded ℓ 0 ((1-U)*F)) (k : Exp α) :
    coeff k (F * PowerSeries.subst U (signedLog 1)) = coeff k F * harmonic (ℓ k) := by
  have hz : constantCoeff U = 0 := by
    simpa using hU.above 1 0 (by simp)
  rw [((Sums.subst hz (signedLog 1)).mul F) k (k.degree + ℓ k) le_self_add]
  simp only [← mul_assoc, coeff_mul_C, truncate_row hU hF, signedLog, PowerSeries.coeff_mk,
    Int.cast_one, one_pow]
  exact sum_harmonic _ le_add_self

def harmonicWeight (ℓ : Exp α →+ ℕ) (F : QRing α) : QRing α :=
  fun k => coeff k F * harmonic (ℓ k)

theorem harmonic_insert_proj (hU : Graded ℓ 1 U) (hF : Graded ℓ 0 ((1-U)*F)) (w : Wt α ι) :
    part w 0 (F * PowerSeries.subst U (signedLog 1)) = harmonicWeight ℓ (part w 0 F) := by
  refine MvPowerSeries.ext fun k => ?_
  change _ = coeff k (part w 0 F) * harmonic (ℓ k)
  simp [coeff_part, harmonic_insert hU hF, ite_mul]

end MirrorPeriods.Lattice
