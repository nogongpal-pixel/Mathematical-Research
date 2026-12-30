module

public import MirrorPeriods.Walk.Factor
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Complete equality of the classical periods

Third coordinate is an integer grading. Only equal numbers of factors
from the two layers can contribute to the constant term.
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Walk

variable {n : ℕ} {s t : ℤ} {P Q : Poly}

def Height (s : ℤ) (P : Poly) : Prop :=
  ∀ v : Z, P.coeff v ≠ 0 → v 2 = s

theorem Height.mul (hp : Height s P) (hq : Height t Q) : Height (s+t) (P*Q) := by
  intro v hv
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum] at hv
  obtain ⟨p, hp₁, hp₂⟩ := exists_ne_zero_of_sum_ne_zero hv
  rw [Finsupp.sum] at hp₂
  obtain ⟨q, hq₁, hq₂⟩ := exists_ne_zero_of_sum_ne_zero hp₂
  have he : p + q = v := by_contra fun h => hq₂ (ite_eq_right h)
  rw [← he, Pi.add_apply, hp _ (Finsupp.mem_support_iff.mp hp₁),
    hq _ (Finsupp.mem_support_iff.mp hq₁)]

theorem Height.pow (hp : Height s P) (m : ℕ) : Height (m*s) (P^m) := by
  induction m with
  | zero => simp [Height, AddMonoidAlgebra.one_def, Finsupp.single_apply]
  | succ m ih => simpa only [Nat.cast_succ, add_mul, one_mul, pow_succ] using ih.mul hp

theorem layer_height (b : Bits n) (s : ℤ) : Height s (layer b s) := by
  intro v hv
  simp only [layer, mono, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hv
  obtain ⟨c, _, hc⟩ := exists_ne_zero_of_sum_ne_zero hv
  simp at hc
  simp [← hc, top_height]

theorem off_diagonal (b : Bits n) {r k : ℕ} (h : r ≠ k) :
    (layer b 1 ^ r * layer b (-1) ^ k).coeff 0 = 0 := by
  by_contra he
  have ht := (((layer_height b 1).pow r).mul ((layer_height b (-1)).pow k)) 0 he
  simp only [Pi.zero_apply, mul_one, mul_neg] at ht
  omega

theorem term (b c : Bits n) (r k : ℕ) :
    (layer b 1 ^ r * layer b (-1) ^ k).coeff 0 =
      (layer c 1 ^ r * layer c (-1) ^ k).coeff 0 := by
  by_cases h : r = k
  · rw [h, ← mul_pow, ← mul_pow, pair_product, pair_product]
  · rw [off_diagonal b h, off_diagonal c h]

def period (P : Poly) (m : ℕ) : ℚ := (P^m).coeff 0

theorem same_period (b c : Bits n) : period (law b) = period (law c) := by
  funext m
  simp only [period, law_layers, smul_pow, add_pow, ← nsmul_eq_mul', AddMonoidAlgebra.coeff_smul,
    AddMonoidAlgebra.coeff_sum, Finsupp.smul_apply, Finsupp.finsetSum_apply, term b c]

end MirrorPeriods.Walk
