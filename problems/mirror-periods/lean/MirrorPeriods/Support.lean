module

public import MirrorPeriods.Gauss
public import Mathlib.RingTheory.MvPowerSeries.Expand
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.ZMod.Basic

/-!
# Lattice projections and separation

Exponents of coefficient variables carry an additive lattice weight. Projection
onto weight zero need not preserve products. The interior lattice point
condition forces the particular factorizations used by the Gauss argument.
-/

@[expose] public section
noncomputable section
open scoped Pointwise
open MvPowerSeries Finset

namespace MirrorPeriods.Lattice

abbrev Ring (α : Type) := MvPowerSeries α ℤ
abbrev Wt (α ι : Type) := (α →₀ ℕ) →+ (ι → ℤ)

variable {α ι : Type}
variable {w : Wt α ι} {D E : Set (ι → ℝ)} {n p : ℕ} {P Q : Ring α}

def embed (v : ι → ℤ) : ι → ℝ := fun i => v i

structure Fano (D : Set (ι → ℝ)) : Prop where
  convex : Convex ℝ D
  zero : 0 ∈ interior D
  unique : ∀ v : ι → ℤ, embed v ∈ interior D → v = 0

def Supported (w : Wt α ι) (D : Set (ι → ℝ)) (P : Ring α) : Prop :=
  ∀ k : α →₀ ℕ, coeff k P ≠ 0 → embed (w k) ∈ D

@[simp] theorem embed_zero : embed (0 : ι → ℤ) = 0 := funext fun _ => Int.cast_zero

theorem embed_add (u v : ι → ℤ) : embed (u+v) = embed u + embed v :=
  funext fun _ => Int.cast_add _ _

theorem embed_smul (n : ℕ) (v : ι → ℤ) : embed (n • v) = (n : ℝ) • embed v :=
  funext fun i => by simp [embed]

theorem expand_pow (hp : 0 < p) (n : ℕ) (Y : Ring α) :
    ((expand p hp.ne').toRingHom ^ n) Y = expand (p ^ n) (pow_ne_zero _ hp.ne') Y := by
  induction n with
  | zero => simp
  | succ n ih =>
    simpa only [pow_succ', expand_mul p hp.ne' _ (pow_ne_zero n hp.ne')] using!
      congrArg (expand p hp.ne') ih


theorem Supported.mul (hP : Supported w D P) (hQ : Supported w E Q) :
    Supported w (D + E) (P * Q) := by
  classical
  intro k hk
  rw [coeff_mul] at hk
  obtain ⟨⟨x,y⟩, hxy, h⟩ := exists_ne_zero_of_sum_ne_zero hk
  simpa only [← mem_antidiagonal.mp hxy, map_add, embed_add] using
    Set.add_mem_add (hP x (left_ne_zero_of_mul h)) (hQ y (right_ne_zero_of_mul h))

theorem Fano.contract (hn : 0 < n) (hD : Fano D) (v : ι → ℤ)
    (hv : embed (n • v) ∈ (((n - 1 : ℕ) : ℝ) • D)) : v = 0 := by
  rw [embed_smul, Set.mem_smul_set] at hv
  obtain ⟨x, hx, e⟩ := hv
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have h := hD.convex.combo_interior_self_mem_interior hD.zero hx
    (div_pos one_pos hp) (div_nonneg (Nat.cast_nonneg (n-1)) hp.le)
    (by rw [← add_div, ← Nat.cast_one (R:=ℝ), ← Nat.cast_add, Nat.add_sub_cancel' hn, div_self hp.ne', Nat.cast_one])
  apply hD.unique v
  simpa only [smul_zero, zero_add, div_eq_inv_mul, mul_smul, e, inv_smul_smul₀ hp.ne'] using h

/-- The Gauss argument only sees these closed dilates. This also permits a unique
interior point relative to a proper affine span. -/
structure Contracting (D : Set (ι → ℝ)) : Prop where
  convex : Convex ℝ D
  zero : 0 ∈ D
  contract : ∀ {n : ℕ}, 0 < n → ∀ v : ι → ℤ,
    embed (n • v) ∈ (((n - 1 : ℕ) : ℝ) • D) → v = 0

theorem Fano.contracting (hD : Fano D) : Contracting D :=
  ⟨hD.convex, interior_subset hD.zero, fun hn => Fano.contract hn hD⟩

theorem Supported.pow_contracting (hD : Contracting D) (hP : Supported w D P) (m : ℕ) :
    Supported w ((m:ℝ) • D) (P ^ m) := by
  classical
  induction m with
  | zero => simp [Supported, coeff_one, Set.zero_smul_set ⟨0, hD.zero⟩]
  | succ n ih =>
    simpa only [pow_succ, Nat.cast_succ, hD.convex.add_smul (Nat.cast_nonneg n) zero_le_one,
      one_smul] using ih.mul hP

theorem Supported.pow (hD : Fano D) (hP : Supported w D P) (m : ℕ) :
    Supported w ((m:ℝ) • D) (P ^ m) :=
  Supported.pow_contracting hD.contracting hP m

theorem Supported.trunc_contracting (hD : Contracting D) (hP : Supported w D P) (p n : ℕ) :
    Supported w (((p ^ n - 1 : ℕ) : ℝ) • D) (Gauss.truncPower p P n) :=
  Supported.pow_contracting hD hP _

theorem Supported.trunc (hD : Fano D) (hP : Supported w D P) (p n : ℕ) :
    Supported w (((p ^ n - 1 : ℕ) : ℝ) • D) (Gauss.truncPower p P n) :=
  Supported.trunc_contracting hD.contracting hP p n

theorem Supported.sub (hP : Supported w D P) (hQ : Supported w D Q) :
    Supported w D (P - Q) := by
  intro k hk
  by_contra h
  exact hk (by rw [map_sub, not_ne_iff.mp (mt (hP k) h), not_ne_iff.mp (mt (hQ k) h), sub_zero])

theorem Supported.sum {β : Type} {s : Finset β} {f : β → Ring α}
    (h : ∀ i ∈ s, Supported w D (f i)) : Supported w D (∑ i ∈ s, f i) := by
  intro k hk
  rw [map_sum] at hk
  exact (exists_ne_zero_of_sum_ne_zero hk).elim fun i ⟨hi, e⟩ => h i hi k e

theorem Supported.expand (hP : Supported w D P) (hp : 0 < p) :
    Supported w ((p:ℝ) • D) (MvPowerSeries.expand p hp.ne' P) := by
  intro k hk
  obtain ⟨l, hl, rfl⟩ := support_expand_subset p hp.ne' P (a := k) hk
  simpa only [map_nsmul, embed_smul] using Set.smul_mem_smul_set (a := (p:ℝ)) (hP l hl)

theorem pieces (hp : 0 < p) {i n : ℕ} (hi : i < n) :
    p ^ (i+1) - 1 + p ^ (i+1) * (p^(n-i) - 1) = p^(n+1) - 1 := by
  rw [Nat.mul_sub, mul_one, ← pow_add, show i+1+(n-i) = n+1 by omega]
  have hmono : p ^ (i+1) ≤ p ^ (n+1) := Nat.pow_le_pow_right hp (Nat.succ_le_succ hi.le)
  have hpos := pow_pos hp (i+1)
  omega

theorem Supported.block_contracting (hp : 0 < p) (hD : Contracting D) (hP : Supported w D P) (n : ℕ) :
    Supported w (((p ^ (n+1) - 1 : ℕ) : ℝ) • D)
      (Gauss.block p (MvPowerSeries.expand p hp.ne').toRingHom P n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [Gauss.block_eq]
    refine (Supported.trunc_contracting hD hP p (n+1)).sub (Supported.sum fun i hi => ?_)
    have H := (ih i (mem_range.mp hi)).mul
      ((Supported.trunc_contracting hD hP p (n-i)).expand (pow_pos hp (i+1)))
    simpa only [expand_pow hp, ← mul_smul, ← Nat.cast_mul, ← hD.convex.add_smul
      (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← Nat.cast_add, pieces hp (mem_range.mp hi)] using H

theorem Supported.block (hp : 0 < p) (hD : Fano D) (hP : Supported w D P) (n : ℕ) :
    Supported w (((p ^ (n+1) - 1 : ℕ) : ℝ) • D)
      (Gauss.block p (MvPowerSeries.expand p hp.ne').toRingHom P n) :=
  Supported.block_contracting hp hD.contracting hP n

open scoped Classical

def pick (w : Wt α ι) (v : ι → ℤ) : Ring α →+ Ring α where
  toFun X k := if w k = v then coeff k X else 0
  map_zero' := funext fun k => by simp [← coeff_apply (0 : Ring α) k]
  map_add' X Y := MvPowerSeries.ext fun k => by
    change (if w k = v then coeff k (X+Y) else 0) =
      (if w k = v then coeff k X else 0) + (if w k = v then coeff k Y else 0)
    simp [ite_add_ite]

abbrev proj (w : Wt α ι) := pick w 0

theorem coeff_pick (w : Wt α ι) (v : ι → ℤ) (X : Ring α) (k : α →₀ ℕ) :
    coeff k (pick w v X) = if w k = v then coeff k X else 0 := rfl

theorem expand_proj (w : Wt α ι) (hn : 0 < n) (Y : Ring α) :
    expand n hn.ne' (proj w Y) = proj w (expand n hn.ne' Y) := by
  refine MvPowerSeries.ext fun k => ?_
  by_cases h : ∃ l : α →₀ ℕ, n • l = k
  · obtain ⟨l, rfl⟩ := h
    simp only [proj, coeff_pick, coeff_expand_smul, map_nsmul, smul_eq_zero, hn.ne', false_or]
  · have hz (X : Ring α) : coeff k (expand n hn.ne' X) = 0 :=
      by_contra fun h' =>
        h (Set.image_subset_range _ _ (support_expand_subset n hn.ne' X (a := k) h'))
    simp [proj, coeff_pick, hz]

theorem Contracting.separate (hn : 0 < n) (hD : Contracting D)
    (hP : Supported w (((n - 1 : ℕ) : ℝ) • D) P) (Y : Ring α)
    {x y : α →₀ ℕ} (hx : coeff x P ≠ 0) (hy : coeff y (expand n hn.ne' Y) ≠ 0)
    (h : w (x+y) = 0) : w x = 0 ∧ w y = 0 := by
  obtain ⟨z, _, rfl⟩ := (support_expand_subset n hn.ne' Y) (show y ∈ Function.support _ from hy)
  simp only [map_add, map_nsmul] at h ⊢
  have he : w x = n • (-w z) := by rw [smul_neg, eq_neg_of_add_eq_zero_left h]
  have hz := neg_eq_zero.mp (hD.contract hn (-w z) (he ▸ hP x hx))
  simp [he, hz]

theorem Fano.separate (hn : 0 < n) (hD : Fano D)
    (hP : Supported w (((n - 1 : ℕ) : ℝ) • D) P) (Y : Ring α)
    {x y : α →₀ ℕ} (hx : coeff x P ≠ 0) (hy : coeff y (expand n hn.ne' Y) ≠ 0)
    (h : w (x+y) = 0) : w x = 0 ∧ w y = 0 :=
  Contracting.separate hn hD.contracting hP Y hx hy h

theorem project_product_contracting (hn : 0 < n) (hD : Contracting D)
    (hP : Supported w (((n - 1 : ℕ) : ℝ) • D) P) (Y : Ring α) :
    proj w (P * expand n hn.ne' Y) = proj w P * expand n hn.ne' (proj w Y) := by
  refine MvPowerSeries.ext fun k => ?_
  rw [expand_proj w hn, proj, coeff_pick, coeff_mul, coeff_mul, ite_sum_zero]
  refine sum_congr rfl fun ⟨x,y⟩ hxy => ?_
  simp only [coeff_pick, ← mem_antidiagonal.mp hxy, ite_mul, zero_mul, mul_ite, mul_zero]
  have hs := Contracting.separate hn hD hP Y (x:=x) (y:=y)
  have hz (hu : w x = 0) (hv : w y = 0) : w (x+y) = 0 := by simp [hu,hv]
  grind only [mul_zero, zero_mul]

theorem project_product (hn : 0 < n) (hD : Fano D)
    (hP : Supported w (((n - 1 : ℕ) : ℝ) • D) P) (Y : Ring α) :
    proj w (P * expand n hn.ne' Y) = proj w P * expand n hn.ne' (proj w Y) :=
  project_product_contracting hn hD.contracting hP Y

theorem separated_contracting (hp : 0 < p) (hD : Contracting D) (hP : Supported w D P) :
    Gauss.Separated p (expand p hp.ne').toRingHom (proj w) P := by
  intro i Y
  simpa only [expand_pow hp] using project_product_contracting (pow_pos hp (i+1)) hD
    (Supported.block_contracting hp hD hP i) Y

theorem separated (hp : 0 < p) (hD : Fano D) (hP : Supported w D P) :
    Gauss.Separated p (expand p hp.ne').toRingHom (proj w) P :=
  separated_contracting hp hD.contracting hP

end MirrorPeriods.Lattice
