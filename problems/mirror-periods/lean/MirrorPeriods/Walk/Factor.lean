module

public import MirrorPeriods.Walk.Polynomial

/-!
# The product of opposite height layers does not see the bits
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Walk

variable {n : ℕ}

theorem mono_zero : mono 0 = 1 := rfl

theorem mono_add (x y : Z) : mono (x+y) = mono x * mono y := by
  simp [mono]

theorem mono_sum {I : Type} (s : Finset I) (f : I → Z) :
    mono (∑ i ∈ s, f i) = ∏ i ∈ s, mono (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, prod_empty, mono_zero]
  | @insert i s hi ih => rw [sum_insert hi, mono_add, ih, prod_insert hi]

def digit (m : ℤ) : Poly := ∑ j, mono (m • dir j)

def layer (b : Bits n) (s : ℤ) : Poly := ∑ c, mono (s • top b c)

theorem law_layers (b : Bits n) :
    law b = mass n • (layer b 1 + layer b (-1)) := by
  simp [law, Fintype.sum_prod_type, step, layer]

theorem factors (b : Bits n) (s : ℤ) :
    layer b s = mono (s • pin) * ∏ i, digit (s * weight b i) := by
  simp only [layer, top, smul_add, Finset.smul_sum, smul_smul, mono_add, mono_sum, digit,
    Fintype.prod_sum, mul_sum]

theorem pair_digit (b : Bits n) (i : Digits n) :
    digit (1 * weight b i) * digit (-1 * weight b i) =
      digit (2^i.val) * digit (-(2^i.val)) := by
  cases h : flips b i
  all_goals simp [weight, h, mul_comm]

theorem pair_product (b : Bits n) :
    layer b 1 * layer b (-1) = ∏ i : Digits n, digit (2^i.val) * digit (-(2^i.val)) := by
  rw [factors, factors, mul_mul_mul_comm, ← mono_add, ← prod_mul_distrib]
  simp only [pair_digit, one_smul, neg_smul, add_neg_cancel, mono_zero]
  exact one_mul _

end MirrorPeriods.Walk
