module

public import MirrorPeriods.Euler
public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib.RingTheory.MvPowerSeries.Order
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Coefficientwise specialization at t = 1

If the coefficient of t^n has total order at least n in the other
variables, specialization is a finite sum at each monomial. We prove the
product and substitution identities needed to remove the auxiliary variable.
-/

@[expose] public section
noncomputable section

namespace MirrorPeriods.Specialization
open MvPowerSeries Finset

variable {α K : Type} [CommRing K]
abbrev Series (α K : Type) [CommRing K] := PowerSeries (MvPowerSeries α K)

def Filtered (f : Series α K) : Prop :=
  ∀ n : ℕ, ↑n ≤ (PowerSeries.coeff n f).order

def atOne (f : Series α K) : MvPowerSeries α K :=
  fun k => ∑ n ∈ range (k.degree+1), coeff k (PowerSeries.coeff n f)

theorem coeff_atOne (f : Series α K) (k : α →₀ ℕ) :
    coeff k (atOne f) = ∑ n ∈ range (k.degree+1), coeff k (PowerSeries.coeff n f) := rfl

variable {f g : Series α K}

theorem Filtered.vanish (hf : Filtered f) {k : α →₀ ℕ} {n : ℕ} (h : k.degree < n) :
    coeff k (PowerSeries.coeff n f) = 0 :=
  coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast h) (hf n))

theorem Filtered.mul (hf : Filtered f) (hg : Filtered g) : Filtered (f*g) := by
  intro n
  refine nat_le_order fun k hk => ?_
  rw [PowerSeries.coeff_mul, map_sum]
  refine sum_eq_zero fun x hx => coeff_of_lt_order (lt_of_lt_of_le ?_ ((add_le_add (hf x.1) (hg x.2)).trans le_order_mul))
  simpa only [← Nat.cast_add, mem_antidiagonal.mp hx, Nat.cast_lt] using hk

theorem Filtered.pow (hf : Filtered f) (n : ℕ) : Filtered (f^n) := by
  induction n with
  | zero =>
    intro m
    cases m
    all_goals simp [PowerSeries.coeff_one]
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem triangle (a b : ℕ) (F : ℕ → ℕ → K)
    (h : ∀ i j, F i j ≠ 0 → i ≤ a ∧ j ≤ b) :
    (∑ n ∈ range (a+b+1), ∑ p ∈ antidiagonal n, F p.1 p.2) =
      ∑ i ∈ range (a+1), ∑ j ∈ range (b+1), F i j := by
  rw [sum_sigma', ← sum_product']
  refine sum_bij_ne_zero (fun q _ _ => q.2) ?_ ?_ ?_ (fun _ _ _ => rfl)
  · exact fun p _ hp => by simpa only [mem_product, mem_range, Nat.lt_succ_iff] using h _ _ hp
  · rintro ⟨n,x⟩ hx _ ⟨m,y⟩ hy _ rfl
    exact congrArg (fun k => (⟨k,x⟩ : Σ _ : ℕ, ℕ × ℕ))
      ((mem_antidiagonal.mp (mem_sigma.mp hx).2).symm.trans (mem_antidiagonal.mp (mem_sigma.mp hy).2))
  · exact fun p _ hp => ⟨⟨p.1+p.2,p⟩,
      mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.add_le_add (h _ _ hp).1 (h _ _ hp).2)),
        mem_antidiagonal.mpr rfl⟩, hp, rfl⟩

theorem mul_atOne (hf : Filtered f) (hg : Filtered g) :
    atOne (f*g) = atOne f * atOne g := by
  classical
  refine MvPowerSeries.ext fun k => ?_
  simp only [coeff_atOne, PowerSeries.coeff_mul, map_sum, coeff_mul, sum_mul, mul_sum]
  rw [sum_sigma', sum_comm]
  refine sum_congr rfl fun m hm => ?_
  rw [← mem_antidiagonal.mp hm, map_add, sum_sigma, sum_comm]
  refine triangle _ _ (fun i j =>
    coeff m.1 (PowerSeries.coeff i f) * coeff m.2 (PowerSeries.coeff j g)) fun i j h => ?_
  exact ⟨le_of_not_gt fun hi => left_ne_zero_of_mul h (hf.vanish hi),
    le_of_not_gt fun hj => right_ne_zero_of_mul h (hg.vanish hj)⟩

theorem atOne_C (x : MvPowerSeries α K) : atOne (PowerSeries.C x) = x := by
  refine MvPowerSeries.ext fun k => ?_
  simp [coeff_atOne, PowerSeries.coeff_C, apply_ite (coeff k)]

theorem pow_atOne (hf : Filtered f) (n : ℕ) : atOne (f^n) = (atOne f)^n := by
  induction n with
  | zero => simpa using atOne_C (1 : MvPowerSeries α K)
  | succ n ih => rw [pow_succ, mul_atOne (hf.pow n) hf, ih, pow_succ]

theorem atOne_zero (hz : PowerSeries.constantCoeff f = 0) :
    constantCoeff (atOne f) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_atOne]
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hz]

theorem subst_finite {u : MvPowerSeries α K} (hu : constantCoeff u = 0)
    (b : PowerSeries K) (k : α →₀ ℕ) :
    coeff k (PowerSeries.subst u b) =
      ∑ i ∈ range (k.degree+1), PowerSeries.coeff i b * coeff k (u^i) := by
  rw [PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero hu)]
  refine finsum_eq_sum_of_support_subset _ fun d hd => mem_range.mpr (by_contra fun h => hd ?_)
  simp only [coeff_of_lt_order (d := k) (lt_of_lt_of_le
    (Nat.cast_lt.mpr (by omega : k.degree < d)) (le_order_pow_of_constantCoeff_eq_zero d hu)), smul_zero]

theorem subst_outer {B : PowerSeries (MvPowerSeries α K)} (hz : PowerSeries.constantCoeff f = 0)
    (n N : ℕ) (hn : n ≤ N) :
    PowerSeries.coeff n (PowerSeries.subst f B) =
      ∑ i ∈ range (N+1), PowerSeries.coeff i B * PowerSeries.coeff n (f^i) := by
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hz)]
  refine finsum_eq_sum_of_support_subset _ fun d hd => mem_range.mpr (by_contra fun h => hd ?_)
  have hv := PowerSeries.le_order_pow_of_constantCoeff_eq_zero d hz
  simp only [PowerSeries.coeff_of_lt_order n (lt_of_lt_of_le
    (Nat.cast_lt.mpr (by omega : n < d)) hv), smul_zero]

theorem subst_atOne (hf : Filtered f) (hz : PowerSeries.constantCoeff f = 0) (b : PowerSeries K) :
    atOne (PowerSeries.subst f (PowerSeries.map (C (σ:=α)) b)) = PowerSeries.subst (atOne f) b := by
  refine MvPowerSeries.ext fun k => ?_
  rw [coeff_atOne, subst_finite (atOne_zero hz)]
  simp_rw [← pow_atOne hf, coeff_atOne, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun n hn => ?_
  simp only [subst_outer hz n _ (Nat.le_of_lt_succ (mem_range.mp hn)), map_sum,
    PowerSeries.coeff_map, coeff_C_mul]

theorem Filtered.subst (hf : Filtered f) (hz : PowerSeries.constantCoeff f = 0)
    (B : PowerSeries (MvPowerSeries α K)) :
    Filtered (PowerSeries.subst f B) := by
  intro n
  refine nat_le_order fun k hk => ?_
  rw [subst_outer hz n n (le_refl n), map_sum]
  exact sum_eq_zero fun i _ => coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr hk)
    (((hf.pow i) n).trans (le_trans le_add_self le_order_mul)))

end MirrorPeriods.Specialization
