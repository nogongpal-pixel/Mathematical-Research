module

public import MirrorPeriods.Cayley

/-!
# Adolphson–Sperber, Conjecture 6.3, in coefficient form

The row data are absolute. In β ⊕ α the left summand indexes the bases
and the right summand indexes the nonbase labels. The prefactor lambda
is included in qExp. Every nonempty row admits any of its labels as a
chart. A row having just the base has no adjustable exponent.
-/

@[expose] public section
noncomputable section
open MvPowerSeries Finset
open scoped Classical
namespace MirrorPeriods.AS
open MirrorPeriods.Lattice Variables Rows

variable {α β ι : Type} [Fintype α] [Fintype β] [DecidableEq β]
variable {a : α → ι → ℤ} {b : β → ι → ℤ} {ρ : α → β}

omit [Fintype β] in
theorem empty_total {i : β} (he : ¬ ∃ j, ρ j = i) (m : α → ℤ) :
    harmonic (total (row ρ i) m) = 0 := by
  have h : row ρ i = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => he ⟨x, mem_row.mp hx⟩
  simp [total, h]

def baseRegular (ρ : α → β) (i : β) (D : QRing α) : QRing α :=
  fun k => -(coeff k D * harmonic (total (row ρ i) (asInt k)))

omit [Fintype β] in
theorem empty_coordinate {i : β} (he : ¬ ∃ j, ρ j = i) (D : QRing α) :
    expSeries (baseRegular ρ i D * D⁻¹) = 1 := by
  have hb : baseRegular ρ i D = 0 := by
    refine MvPowerSeries.ext fun k => ?_
    rw [map_zero, coeff_apply, baseRegular, empty_total he, mul_zero, neg_zero]
  rw [hb, zero_mul, exp_zero]

variable [DecidableEq α]

/-- The centered unit of a nonempty row uses every exponent in its
chart exactly once, with zeros outside the allowed relations. -/
theorem q_support (hD : Distinguished a b ρ) (c : Coordinate) (j : α)
    (e : β ⊕ α → ℤ) (he : qCoeff c (shifted a b ρ) ρ j e ≠ 0) :
    ∃ l : β ⊕ α → ℤ, CayleyRelation a b ρ l ∧ Signs j l ∧
      e = Pi.single (label c ρ j) 1 + l := by
  by_cases hk : ∃ k, qExp c ρ j k = e
  · obtain ⟨k, rfl⟩ := hk
    rw [qCoeff_at] at he
    have h := (exponents a b ρ j (inLambda ρ j k)).mpr
      ⟨k, (unit_integral (centered hD) c j).2.1 k he, rfl⟩
    exact ⟨_, h.1, h.2, rfl⟩
  · simp [qCoeff, hk] at he

theorem integral_chart (hD : Distinguished a b ρ) (c : Coordinate) (j : α)
    (e : β ⊕ α → ℤ) :
    ∃ n : ℤ, (n:ℚ) = qCoeff c (shifted a b ρ) ρ j e :=
  integral_coordinate (centered hD) c j e

/-- Full coefficient array indexed by the original coordinate and the
original integer monomial exponent. For a base-only row the unit is one
by empty_coordinate. -/
def coefficient (a : α → ι → ℤ) (b : β → ι → ℤ) (ρ : α → β)
    (p : β ⊕ α) (e : β ⊕ α → ℤ) : ℚ :=
  match p with
  | .inr j => qCoeff .label (shifted a b ρ) ρ j e
  | .inl i =>
      if h : ∃ j, ρ j = i then qCoeff .base (shifted a b ρ) ρ h.choose e
      else if e = Pi.single (.inl i) 1 then 1 else 0

theorem conjecture_6_3 (hD : Distinguished a b ρ) (p : β ⊕ α) (e : β ⊕ α → ℤ) :
    ∃ n : ℤ, (n:ℚ) = coefficient a b ρ p e := by
  cases p with
  | inl i =>
    by_cases he : ∃ j, ρ j = i
    · simpa only [coefficient, dite_eq_left he] using integral_chart hD .base he.choose e
    · exact ⟨if e = Pi.single (.inl i) 1 then 1 else 0, by
        simp [coefficient, he, apply_ite Int.cast]⟩
  | inr j => exact integral_chart hD .label j e

end MirrorPeriods.AS
