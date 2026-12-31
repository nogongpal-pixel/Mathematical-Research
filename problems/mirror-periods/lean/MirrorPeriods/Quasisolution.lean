module

public import MirrorPeriods.Base

/-!
# The two quasisolutions in Adolphson–Sperber, Theorem 4.11 and §6

Coordinates z are the negatives of the nonbase lambda coordinates
divided by the corresponding base lambda coordinate. The common initial
monomial has been removed from F and G. The exponent chart for both
numerators records the row sum at j.
-/

@[expose] public section
noncomputable section
open MvPowerSeries Finset
open scoped Classical
namespace MirrorPeriods.AS
open MirrorPeriods.Lattice Variables Rows

inductive Coordinate
  | base
  | label

variable {α β ι : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- For the base coordinate the factor is -H_s on the ordinary support.
For the j-th coordinate it is -H_{m_j} there, with a factorial correction
at a negative m_j. -/
def factor (c : Coordinate) (ρ : α → β) (j : α) (m : α → ℤ) : ℚ :=
  match c with
  | .base => -(markedPeriod ρ j m * harmonic (total (row ρ (ρ j)) m))
  | .label =>
    if 0 ≤ m j then -(multinomial (row ρ (ρ j)) m * harmonic (m j).toNat)
    else correction ρ j m

def regular (c : Coordinate) (v : α → ι → ℤ) (ρ : α → β) (j : α) : QRing α :=
  fun k =>
    let m := decode .trueMap ρ j k
    if relation v m = 0 then factor c ρ j m * remaining ρ j m else 0

def quotient (c : Coordinate) (v : α → ι → ℤ) (ρ : α → β) (j : α) : QRing α :=
  regular c v ρ j * (period .trueMap v ρ j)⁻¹

variable {v : α → ι → ℤ} {ρ : α → β}

omit [Fintype β] in
theorem factor_label (ρ : α → β) (j : α) (m : α → ℤ) :
    factor .label ρ j m = markedNumerator ρ j m + factor .base ρ j m := by
  by_cases h : 0 ≤ m j
  all_goals simp [factor, markedNumerator, markedPeriod, h, mul_sub]
  ring

theorem base_eq (v : α → ι → ℤ) (ρ : α → β) (j : α) :
    quotient .base v ρ j = -totalLog v ρ j := by
  rw [quotient, totalLog, ← neg_mul]
  refine congrArg (· * _) (MvPowerSeries.ext fun k => ?_)
  simp [map_neg, coeff_apply, regular, harmonicWeight, factor, period, total_true, ite_mul,
    mul_right_comm, neg_ite]

theorem label_eq (v : α → ι → ℤ) (ρ : α → β) (j : α) :
    quotient .label v ρ j = logMirror .trueMap v ρ j - totalLog v ρ j := by
  rw [sub_eq_add_neg, ← base_eq, quotient, quotient, logMirror, ← add_mul]
  refine congrArg (· * _) (MvPowerSeries.ext fun k => ?_)
  simp [map_add, coeff_apply, regular, factor_label, numerator, add_mul, ite_add_ite]

theorem quotient_const (c : Coordinate) (v : α → ι → ℤ) (ρ : α → β) (j : α) :
    constantCoeff (quotient c v ρ j) = 0 := by
  cases c
  all_goals simp [label_eq, base_eq, totalLog_const, log_const]

theorem quotient_pure (c : Coordinate) (v : α → ι → ℤ) (ρ : α → β) (j : α) :
    Pure (weight .trueMap v ρ j) (quotient c v ρ j) := by
  rw [quotient, period_eq]
  refine Pure.mul ?_ ((pure_part _ _).inv (by simp [← period_eq, period_const]))
  intro k hk
  exact by_contra fun he => hk (ite_eq_right he)

theorem exp_quotient_integral_contracting (hD : Contracting (delta v ρ)) (c : Coordinate) (j : α) :
    Integral (expSeries (quotient c v ρ j)) := by
  cases c with
  | base =>
    rw [base_eq, exp_neg (totalLog_const _ _ _)]
    exact (totalLog_integral_contracting hD j).inv (exp_const (totalLog_const _ _ _))
  | label =>
    rw [label_eq]
    exact integral_exp_sub (log_const _ _ _ _) (totalLog_const _ _ _)
      (integrality_contracting hD .trueMap j) (totalLog_integral_contracting hD j)

theorem exp_quotient_integral (hD : Fano (delta v ρ)) (c : Coordinate) (j : α) :
    Integral (expSeries (quotient c v ρ j)) :=
  exp_quotient_integral_contracting hD.contracting c j

end MirrorPeriods.AS
