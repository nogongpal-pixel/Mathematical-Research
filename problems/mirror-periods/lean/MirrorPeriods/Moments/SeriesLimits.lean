module

public import MirrorPeriods.Moments.Series
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Order.Field

/-!
# Coefficientwise limits and triangular recursion
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Moments

open PowerSeries PowerSeries.WithPiTopology Filter
open scoped Topology

variable {ι : Type*} {l : Filter ι} {A B : ι → PS} {a b : PS}

def lower (n : ℕ) (a b : PS) :=
  ∑ i ∈ range n, coeff i a * coeff (n-i) b

theorem coeff_product (n : ℕ) (a b : PS) :
    coeff n (a*b) = lower n a b + coeff n a * constantCoeff b := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ,
    Nat.sub_self, coeff_zero_eq_constantCoeff_apply, lower]

theorem coeff_division (hb : constantCoeff b ≠ 0) (a : PS) (n : ℕ) :
    coeff n (a*b⁻¹) = (coeff n a - lower n (a*b⁻¹) b) / constantCoeff b := by
  rw [eq_div_iff hb, eq_sub_iff_add_eq, add_comm, ← coeff_product, mul_assoc,
    PowerSeries.inv_mul_cancel b hb, mul_one]

theorem lim_coeff (ha : Tendsto A l (𝓝 a)) (n : ℕ) :
    Tendsto (fun i => coeff n (A i)) l (𝓝 (coeff n a)) :=
  (tendsto_iff_coeff_tendsto ℝ _ _ _).mp ha n

theorem lim_const (ha : Tendsto A l (𝓝 a)) :
    Tendsto (fun i => constantCoeff (A i)) l (𝓝 (constantCoeff a)) := by
  simpa only [coeff_zero_eq_constantCoeff_apply] using lim_coeff ha 0

theorem lim_lower {n : ℕ} (hb : Tendsto B l (𝓝 b))
    (ha : ∀ m < n, Tendsto (fun i => coeff m (A i)) l (𝓝 (coeff m a))) :
    Tendsto (fun i => lower n (A i) (B i)) l (𝓝 (lower n a b)) := by
  exact tendsto_finsetSum (range n) fun j hj =>
    (ha j (mem_range.mp hj)).mul (lim_coeff hb (n-j))

theorem lim_division (ha : Tendsto A l (𝓝 a)) (hb : Tendsto B l (𝓝 b))
    (hne : constantCoeff b ≠ 0) :
    Tendsto (fun i => A i * (B i)⁻¹) l (𝓝 (a*b⁻¹)) := by
  rw [tendsto_iff_coeff_tendsto]
  intro n
  induction n using Nat.strong_induction_on with | h n ih =>
  rw [coeff_division hne]
  exact (((lim_coeff ha n).sub (lim_lower hb ih)).div (lim_const hb) hne).congr'
    ((lim_const hb).eventually_ne hne |>.mono fun i hi => (coeff_division hi (A i) n).symm)

theorem lim_C {v : ι → ℝ} {x : ℝ} (hv : Tendsto v l (𝓝 x)) :
    Tendsto (fun i => (C (v i) : PS)) l (𝓝 (C x)) := by
  rw [tendsto_iff_coeff_tendsto]
  intro m
  by_cases hm : m = 0
  · simpa [hm, coeff_C] using hv
  simp [hm, coeff_C, tendsto_const_nhds]

theorem lim_θ (ha : Tendsto A l (𝓝 a)) :
    Tendsto (fun i => θ (A i)) l (𝓝 (θ a)) := by
  refine (tendsto_iff_coeff_tendsto ℝ _ _ _).mpr fun m => ?_
  simpa only [coeff_θ] using (lim_coeff ha m).mul_const (m : ℝ)

end MirrorPeriods.Moments
