module

public import MirrorPeriods.Twist

/-!
# Integrality of the lambda-coordinate factors

Original exponents for the units are obtained by adjoining a coordinate
minus the row total at every base label. Multiplication by lambda itself
then translates exponents by one standard basis vector.
-/

@[expose] public section
noncomputable section
open MvPowerSeries Finset
open scoped Classical
namespace MirrorPeriods.AS
open MirrorPeriods.Lattice Variables Rows

variable {α β ι : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

def parity (ρ : α → β) (j : α) : Exp α →+ ℤ where
  toFun k := ∑ x, decode .trueMap ρ j k x
  map_zero' := by simp
  map_add' _ _ := by simp [sum_add_distrib]

def F (v : α → ι → ℤ) (ρ : α → β) (j : α) : QRing α :=
  twist (parity ρ j) (period .trueMap v ρ j)

def G (c : Coordinate) (v : α → ι → ℤ) (ρ : α → β) (j : α) : QRing α :=
  twist (parity ρ j) (regular c v ρ j)

def coordinateUnit (c : Coordinate) (v : α → ι → ℤ) (ρ : α → β) (j : α) : QRing α :=
  expSeries (G c v ρ j * (F v ρ j)⁻¹)

theorem unit_eq (c : Coordinate) (v : α → ι → ℤ) (ρ : α → β) (j : α) :
    coordinateUnit c v ρ j = twist (parity ρ j) (expSeries (quotient c v ρ j)) := by
  rw [coordinateUnit, F, G, twist_exp _ (quotient_const _ _ _ _), quotient, map_mul,
    twist_inv _ (period_const _ _ _ _)]

theorem unit_integral_contracting {v : α → ι → ℤ} {ρ : α → β} (hD : Contracting (delta v ρ))
    (c : Coordinate) (j : α) :
    Integral (coordinateUnit c v ρ j) ∧ Pure (weight .trueMap v ρ j) (coordinateUnit c v ρ j) ∧
    constantCoeff (coordinateUnit c v ρ j) = 1 := by
  rw [unit_eq]
  exact ⟨twist_integral _ (exp_quotient_integral_contracting hD c j),
    twist_pure _ ((quotient_pure c v ρ j).exp (quotient_const _ _ _ _)),
    (const_twist _ _).trans (exp_const (quotient_const _ _ _ _))⟩

theorem unit_integral {v : α → ι → ℤ} {ρ : α → β} (hD : Fano (delta v ρ))
    (c : Coordinate) (j : α) :
    Integral (coordinateUnit c v ρ j) ∧ Pure (weight .trueMap v ρ j) (coordinateUnit c v ρ j) ∧
    constantCoeff (coordinateUnit c v ρ j) = 1 :=
  unit_integral_contracting hD.contracting c j

def adjoin (ρ : α → β) : (α → ℤ) →+ (β ⊕ α → ℤ) where
  toFun m := Sum.elim (fun i => -∑ x ∈ row ρ i, m x) m
  map_zero' := funext <| Sum.rec (fun i => by simp) (fun _ => rfl)
  map_add' _ _ := funext <| Sum.rec (fun i => by simp [sum_add_distrib, add_comm]) (fun _ => rfl)

def inLambda (ρ : α → β) (j : α) : Exp α →+ (β ⊕ α → ℤ) :=
  (adjoin ρ).comp (decode .trueMap ρ j)

def label (c : Coordinate) (ρ : α → β) (j : α) : β ⊕ α :=
  match c with
  | .base => .inl (ρ j)
  | .label => .inr j

def qExp (c : Coordinate) (ρ : α → β) (j : α) (k : Exp α) : β ⊕ α → ℤ :=
  Pi.single (label c ρ j) 1 + inLambda ρ j k

omit [Fintype β] in
theorem inLambda_injective (ρ : α → β) (j : α) : Function.Injective (inLambda ρ j) := by
  intro k l h
  have h' : decode .trueMap ρ j k = decode .trueMap ρ j l :=
    funext fun x => congrFun h (.inr x)
  simpa only [encode_decode] using congrArg (encode .trueMap ρ j) h'

omit [Fintype β] in
theorem qExp_injective (c : Coordinate) (ρ : α → β) (j : α) :
    Function.Injective (qExp c ρ j) :=
  fun _ _ he => inLambda_injective ρ j (add_left_cancel he)

/-- The coefficient of the Laurent monomial of exponent e in the original q. -/
def qCoeff (c : Coordinate) (v : α → ι → ℤ) (ρ : α → β) (j : α) (e : β ⊕ α → ℤ) : ℚ :=
  if h : ∃ k, qExp c ρ j k = e then coeff h.choose (coordinateUnit c v ρ j) else 0

theorem qCoeff_at (c : Coordinate) (v : α → ι → ℤ) (ρ : α → β) (j : α) (k : Exp α) :
    qCoeff c v ρ j (qExp c ρ j k) = coeff k (coordinateUnit c v ρ j) := by
  have h : ∃ l, qExp c ρ j l = qExp c ρ j k := ⟨k, rfl⟩
  rw [qCoeff, dite_eq_left h, qExp_injective c ρ j h.choose_spec]

theorem integral_coordinate_contracting {v : α → ι → ℤ} {ρ : α → β} (hD : Contracting (delta v ρ))
    (c : Coordinate) (j : α) (e : β ⊕ α → ℤ) : ∃ n : ℤ, (n:ℚ) = qCoeff c v ρ j e := by
  by_cases he : ∃ k, qExp c ρ j k = e
  · obtain ⟨k, rfl⟩ := he
    simpa only [qCoeff_at] using (unit_integral_contracting hD c j).1 k
  · exact ⟨0, by simp [qCoeff, he]⟩

theorem integral_coordinate {v : α → ι → ℤ} {ρ : α → β} (hD : Fano (delta v ρ))
    (c : Coordinate) (j : α) (e : β ⊕ α → ℤ) : ∃ n : ℤ, (n:ℚ) = qCoeff c v ρ j e :=
  integral_coordinate_contracting hD.contracting c j e

end MirrorPeriods.AS
