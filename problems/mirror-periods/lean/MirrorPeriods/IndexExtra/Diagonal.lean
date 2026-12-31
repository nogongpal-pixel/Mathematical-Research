module

public import MirrorPeriods.IndexExtra.LoopCoordinates
public import MirrorPeriods.IndexExtra.Roots

/-!
# Diagonal symmetries, coordinate recurrences and the determinant
-/

@[expose] public section
namespace MirrorPeriods.Index

variable {n : ℕ}

abbrev DiagonalData (n : ℕ) := ℂˣ × (Position n → ℂˣ)

/-- The first factor acts on the isolated square in even dimension.
In odd dimension its equation forces it to be the identity. -/
def Preserves (g : DiagonalData n) : Prop :=
  g.1 ^ multiplier n = 1 ∧ ∀ i, g.2 i ^ beta i * g.2 (arrowTarget i) = 1

variable {g h : DiagonalData n}

theorem Preserves.mul (hg : Preserves g) (hh : Preserves h) : Preserves (g*h) := by
  constructor
  · simp [mul_zpow,hg.1,hh.1]
  intro i
  simp only [Prod.snd_mul, Pi.mul_apply, mul_zpow]
  rw [mul_mul_mul_comm, hg.2, hh.2, mul_one]

theorem Preserves.inv (hg : Preserves g) : Preserves g⁻¹ := by
  constructor
  · simp [hg.1]
  intro i
  simp only [Prod.snd_inv, Pi.inv_apply, inv_zpow]
  rw [← mul_inv, hg.2, inv_one]

def diagonal (n : ℕ) : Subgroup (DiagonalData n) where
  carrier := {g | Preserves g}
  one_mem' := by simp [Preserves]
  mul_mem' := fun hg hh => Preserves.mul hg hh
  inv_mem' := fun hg => Preserves.inv hg

abbrev Diagonal (n : ℕ) := ↥(diagonal n)

noncomputable def detChar (n : ℕ) : Diagonal n →* ℂˣ where
  toFun g := g.val.1 * ∏ i, g.val.2 i
  map_one' := by simp
  map_mul' := by
    intro g h
    simp only [Subgroup.coe_mul, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, Finset.prod_mul_distrib]
    rw [mul_mul_mul_comm]

theorem Preserves.formula (hg : Preserves g) (i : Position n) :
    g.2 i = g.2 (firstSlot n) ^ powerAt i := by
  rcases i with ⟨i,hi⟩
  induction i with
  | zero => simp [firstSlot,powerAt,slot_zero]
  | succ i ih =>
    let j : Position n := ⟨i, by omega⟩
    have hj : j.val+1 < (loop n).length := hi
    have ht : arrowTarget j = ⟨i+1,hi⟩ := by rw [arrowTarget,dite_eq_left hj]
    have he := power_equation j
    rw [ht, ite_eq_left hj] at he
    rw [← ht, ← (mul_eq_one_iff_inv_eq.mp (hg.2 j)), show g.2 j = _ from ih j.isLt]
    rw [ht, ← zpow_mul, ← zpow_neg]
    congr 1
    rw [mul_comm]
    exact neg_eq_of_add_eq_zero_right he

theorem Preserves.order (hg : Preserves g) :
    g.2 (firstSlot n) ^ (loopDegree n * mPrime n) = 1 := by
  have he := power_equation (finalSlot n)
  rw [ite_eq_right (by rw [finalSlot_end]; omega)] at he
  rw [← he, mul_comm, zpow_add, zpow_mul, ← hg.formula, ← hg.formula]
  exact hg.2 _

theorem diag_ext {x y : Diagonal n} (hs : x.val.1 = y.val.1)
    (hf : x.val.2 (firstSlot n) = y.val.2 (firstSlot n)) : x = y := by
  have hx : Preserves x.val := x.property
  have hy : Preserves y.val := y.property
  refine Subtype.ext (Prod.ext hs (funext fun i => ?_))
  rw [hx.formula i,hy.formula i,hf]

theorem prod_powers {ι : Type} (s : Finset ι) (z : ℂˣ) (f : ι → ℤ) :
    ∏ i ∈ s, z ^ f i = z ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi,ih,zpow_add]

theorem det_formula (x : Diagonal n) :
    detChar n x = x.val.1 * x.val.2 (firstSlot n) ^ (U n * E n) := by
  have hx : Preserves x.val := x.property
  change x.val.1 * ∏ i, x.val.2 i = _
  congr 1
  rw [← power_sum, ← prod_powers]
  exact Finset.prod_congr rfl (fun i _ => hx.formula i)

end MirrorPeriods.Index
