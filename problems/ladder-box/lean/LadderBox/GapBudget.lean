import LadderBox.GapBound
import LadderBox.GammaDominance

/-!
# Growth of the ladder coefficient budget in the gamma variables
-/

namespace LadderBox.OrderedGaps

open Finset

variable {n k p : ℕ} (hkp : k ≤ p) (hpn : p ≤ n) {x : ℝ} (hx : 0 < x)
    {t : Option (Fin n) → ℝ} (ht : ∀ j, 0 < t j)

/-- Place the t₀ variable at `none` and the remaining n variables at `some i`. -/
noncomputable def Sector.ofGamma (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x)
    (ht : ∀ j, 0 < t j) : Sector n where
  k := k
  p := p
  hkp := hkp
  hpn := hpn
  τ := t none / x
  t i := t (some i)
  hτ := div_pos (ht none) hx
  ht i := ht (some i)

/-- This constant depends on n, the sector, and x. Compute it by setting
all gamma variables to one, keeping the factor 1/x. -/
noncomputable def budgetConstant (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x) : ℝ :=
  1 + (Sector.ofGamma hkp hpn hx (t := fun _ => 1) (fun _ => zero_lt_one)).budget

theorem one_le_budgetConstant : 1 ≤ budgetConstant hkp hpn hx :=
  le_add_of_nonneg_right (Sector.budget_pos _).le

def Source.index (s : Source n) : Option (Fin n) :=
  match s with
  | .base => none
  | .u j | .v j | .uv j => some j

theorem gammaWeight_eq (s : Source n) :
    (Sector.ofGamma hkp hpn hx ht).weight s =
    (Sector.ofGamma hkp hpn hx (t := fun _ => 1) (fun _ => zero_lt_one)).weight s *
      t s.index := by
  cases s <;> simp [Sector.ofGamma, Sector.weight, Source.index, div_eq_mul_inv, mul_comm]

theorem gammaNormalized_eq (i : Fin n) (s : Source n) :
    (Sector.ofGamma hkp hpn hx ht).normalized i s =
    (Sector.ofGamma hkp hpn hx (t := fun _ => 1) (fun _ => zero_lt_one)).normalized i s *
      (t s.index / t (mainTerm k p i).index) := by
  rw [Sector.normalized, Sector.normalized, gammaWeight_eq hkp hpn hx ht s,
    gammaWeight_eq hkp hpn hx ht, div_mul_div_comm]
  rfl

theorem gammaRowMass_le (i : Fin n) :
    (Sector.ofGamma hkp hpn hx ht).rowMass i ≤
      (Sector.ofGamma hkp hpn hx (t := fun _ => 1) (fun _ => zero_lt_one)).rowMass i *
        Real.exp (2 * gammaLogSize t) :=
  let r₀ := Sector.ofGamma hkp hpn hx (t := fun _ => 1) (fun _ => zero_lt_one)
  calc
    _ = ∑ s ∈ sources i, (Sector.ofGamma hkp hpn hx ht).normalized i s :=
      Sector.rowMass_eq _ _
    _ ≤ ∑ s ∈ sources i, r₀.normalized i s * Real.exp (2 * gammaLogSize t) :=
      sum_le_sum fun s _ => (gammaNormalized_eq hkp hpn hx ht i s).trans_le
        (mul_le_mul_of_nonneg_left (gammaRatio_le ht _ _) (r₀.normalized_pos i s).le)
    _ = _ := by rw [← sum_mul, ← r₀.rowMass_eq]

/-- Exponential majorant with a constant independent of all gamma variables. -/
theorem gamma_budget_le :
    1 + (Sector.ofGamma hkp hpn hx ht).budget ≤
      budgetConstant hkp hpn hx * Real.exp (2 * gammaLogSize t) :=
  let E := Real.exp (2 * gammaLogSize t)
  let r₀ := Sector.ofGamma hkp hpn hx (t := fun _ => 1) (fun _ => zero_lt_one)
  have h1 : 1 ≤ 1 * E := le_mul_of_one_le_right zero_le_one (Real.one_le_exp
    (mul_nonneg zero_le_two (gammaLogSize_nonneg t)))
  calc
    _ ≤ 1 * E + (1 * E + ∑ i, r₀.rowMass i * E) :=
      add_le_add h1 (add_le_add h1 (sum_le_sum fun i _ => gammaRowMass_le hkp hpn hx ht i))
    _ = _ := by rw [← sum_mul, ← add_mul, ← add_mul, budgetConstant, Sector.budget]

end LadderBox.OrderedGaps
