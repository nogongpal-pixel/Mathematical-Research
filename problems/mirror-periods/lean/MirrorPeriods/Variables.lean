module

public import MirrorPeriods.Harmonic
public import Mathlib.Algebra.MvPolynomial.Coeff

/-!
# Substituting a finite sum of labelled variables

The coefficients are computed with mathlib's multinomial theorem, retaining
the support condition even for a row with no other labels.
-/

@[expose] public section
noncomputable section
open MvPowerSeries Finset
namespace MirrorPeriods.Variables
open MirrorPeriods.Lattice

variable {α : Type}
abbrev Exp (α : Type) := α →₀ ℕ

def vars (K : Type) [CommRing K] (T : Finset α) : MvPowerSeries α K :=
  ∑ i ∈ T, X i

theorem const_vars (K : Type) [CommRing K] (T : Finset α) :
    constantCoeff (vars K T) = 0 := by simp [vars]

theorem rational_vars (T : Finset α) : rational (vars ℤ T) = vars ℚ T := by
  simp [vars, rational]

def count (T : Finset α) (k : Exp α) : ℕ := ∑ i ∈ T, k i
def multi (T : Finset α) (k : Exp α) : ℚ := Nat.multinomial T k

def sub (T : Finset α) : PowerSeries ℚ →ₐ[ℚ] QRing α :=
  PowerSeries.substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero (const_vars ℚ T))

theorem sub_apply (T : Finset α) (g : PowerSeries ℚ) :
    sub T g = PowerSeries.subst (vars ℚ T) g := by
  rw [sub, PowerSeries.coe_substAlgHom]

@[simp] theorem sub_X (T : Finset α) :
    sub T PowerSeries.X = vars ℚ T := by
  rw [sub_apply, PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero (const_vars ℚ T))]

theorem count_of_subset {T : Finset α} {k : Exp α} (h : k.support ⊆ T) : count T k = k.degree :=
  (Finsupp.sum_of_support_subset k h (fun _ m => m) (fun _ _ => rfl)).symm

variable [DecidableEq α]

theorem coeff_vars_pow [Fintype α] (T : Finset α) (k : Exp α) (n : ℕ) :
    coeff k (vars ℚ T ^ n) =
      if k.degree = n then (if k.support ⊆ T then multi T k else 0) else 0 := by
  let u : α → ℚ := fun i => if i ∈ T then 1 else 0
  have e : vars ℚ T = MvPolynomial.coeToMvPowerSeries.ringHom
      (∑ i, u i • MvPolynomial.X i) := by
    simp only [u, ite_smul, one_smul, zero_smul, ← sum_filter, map_sum,
      MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X]
    simp [vars]
  rw [e, ← map_pow, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
    MvPolynomial.coeff_coe, MvPolynomial.coeff_linearCombination_X_pow_of_fintype]
  refine congrArg (fun z : ℚ => if k.degree = n then z else 0) ?_
  by_cases h : k.support ⊆ T
  · rw [ite_eq_left h, Finsupp.prod, prod_eq_one (fun i hi => by simp [u, h hi]),
      mul_one, Finsupp.multinomial_eq_of_support_subset h, multi]
  · obtain ⟨i, hi, ht⟩ := not_subset.mp h
    rw [ite_eq_right h, Finsupp.prod, prod_eq_zero hi
      (by simp [u, ht, zero_pow (Finsupp.mem_support_iff.mp hi)]), mul_zero]

theorem coeff_sub [Fintype α] (T : Finset α) (k : Exp α) (g : PowerSeries ℚ) :
    coeff k (sub T g) =
      if k.support ⊆ T then multi T k * PowerSeries.coeff (count T k) g else 0 := by
  rw [sub_apply, Specialization.subst_finite (const_vars _ _)]
  simp only [coeff_vars_pow, mul_ite, mul_zero, sum_ite_eq, mem_range, Nat.lt_succ_self, ite_true]
  simp +contextual [count_of_subset, mul_comm]

omit [DecidableEq α] in
theorem multi_eq (T : Finset α) (k : Exp α) :
    multi T k = ((count T k).factorial : ℚ) / ∏ i ∈ T, ((k i).factorial : ℚ) := by
  have h := Nat.multinomial_spec T k
  apply (eq_div_iff (prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k i)))).mpr
  rw [mul_comm, multi, count, ← Nat.cast_prod, ← Nat.cast_mul, h]

omit [DecidableEq α] in
theorem geom_unit (T : Finset α) :
    (1 - vars ℚ T) * sub T Harmonic.geom = 1 := by
  simpa [mul_comm] using congrArg (sub T) Harmonic.geom_inv

theorem coeff_geom [Fintype α] (T : Finset α) (k : Exp α) :
    coeff k (sub T Harmonic.geom) = if k.support ⊆ T then multi T k else 0 := by
  simp [coeff_sub, Harmonic.geom]

end MirrorPeriods.Variables
