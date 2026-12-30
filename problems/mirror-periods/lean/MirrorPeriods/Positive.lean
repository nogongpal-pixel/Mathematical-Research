module

public import MirrorPeriods.Integrality

/-!
# A sufficient condition for positivity

Normalize the whole unprojected product by its weight-zero part. For each
nonzero weight one suitable row gives a recursion with nonnegative
coefficients and strictly smaller total degree.
-/

@[expose] public section
noncomputable section
open MvPowerSeries Finset
open scoped Classical

namespace MirrorPeriods.Lattice
open Variables

variable {α ι : Type} {w : Wt α ι} {F G : QRing α}

def Nonnegative (F : QRing α) : Prop := ∀ k, 0 ≤ coeff k F

theorem nonnegative_one (α : Type) : Nonnegative (1 : QRing α) := by
  intro k
  rw [coeff_one]
  exact iteInduction (fun _ => zero_le_one) (fun _ => le_rfl)

theorem Nonnegative.part_zero (hF : Nonnegative F) (w : Wt α ι) :
    Nonnegative (part w 0 F) := by
  intro k
  rw [coeff_part]
  exact iteInduction (fun _ => hF k) (fun _ => le_rfl)

theorem Nonnegative.mul (hF : Nonnegative F) (hG : Nonnegative G) :
    Nonnegative (F * G) := by
  intro k
  rw [coeff_mul]
  exact sum_nonneg fun p _ => mul_nonneg (hF p.1) (hG p.2)

theorem Nonnegative.pow (hF : Nonnegative F) (n : ℕ) : Nonnegative (F ^ n) := by
  induction n with
  | zero => simpa using nonnegative_one α
  | succ n ih => simpa only [pow_succ] using ih.mul hF

theorem Nonnegative.exp (hF : Nonnegative F) (hz : constantCoeff F = 0) :
    Nonnegative (expSeries F) := by
  intro k
  rw [coeff_expSeries hz]
  exact sum_nonneg fun i _ => div_nonneg (hF.pow i k) (Nat.cast_nonneg _)

theorem coeff_at_weight (w : Wt α ι) (F : QRing α) (k : Exp α) :
    coeff k (part w (w k) F) = coeff k F := by simp [coeff_part]

theorem step_nonnegative (F : QRing α) (k : Exp α)
    (h : ∀ l : Exp α, l.degree < k.degree → 0 ≤ coeff l F)
    (i : α) : 0 ≤ coeff k (X i * F) := by
  rw [X, coeff_monomial_mul]
  split_ifs with hi
  · have e := congrArg Finsupp.degree (tsub_add_cancel_of_le hi)
    rw [map_add, Finsupp.degree_single] at e
    simpa only [one_mul] using h (k - Finsupp.single i 1) (by omega)
  · exact le_rfl

theorem row_recurrence (h0 : part w 0 F = 1)
    (h : ∀ u : ι → ℤ, u ≠ 0 → ∃ T : Finset α, part w u ((1 - vars ℚ T)*F) = 0) :
    Nonnegative F := by
  intro k
  induction hn : k.degree using Nat.strong_induction_on generalizing k with | h n ih =>
    by_cases hw : w k = 0
    · rw [← coeff_at_weight w, hw, h0]
      exact nonnegative_one α k
    obtain ⟨T, hT⟩ := h _ hw
    have e := coeff_at_weight w ((1 - vars ℚ T) * F) k
    rw [hT, map_zero, sub_mul, one_mul, map_sub, eq_comm, sub_eq_zero] at e
    rw [e, vars, sum_mul, map_sum]
    exact sum_nonneg fun i _ => step_nonnegative F k
      (fun l hl => ih l.degree (hl.trans_eq hn) l rfl) i

/-- Projection then normalization preserves nonnegativity under the
row omission condition. -/
theorem normalized_positive (hc : constantCoeff F = 1)
    (h : ∀ u : ι → ℤ, u ≠ 0 → ∃ T : Finset α, part w u ((1 - vars ℚ T)*F) = 0)
    (hG : Nonnegative G) : Nonnegative (part w 0 (F*G) * (part w 0 F)⁻¹) := by
  let J := (part w 0 F)⁻¹
  have hA : constantCoeff (part w 0 F) ≠ 0 := by simp [const_part, hc]
  have hj : Pure w J := (pure_part _ _).inv hA
  have hn : Nonnegative (J * F) := by
    refine row_recurrence (w := w) ?_ ?_
    · rw [part_mul hj]
      exact MvPowerSeries.inv_mul_cancel _ hA
    intro u hu
    obtain ⟨T, hT⟩ := h u hu
    exact ⟨T, by rw [mul_left_comm, part_mul hj, hT, mul_zero]⟩
  rw [mul_comm, ← part_mul hj, ← mul_assoc]
  exact (hn.mul hG).part_zero w

end MirrorPeriods.Lattice
