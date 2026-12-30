module

public import MirrorPeriods.Walk.Period
public import MirrorPeriods.Walk.Shape
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Real step laws

We transport the rational coefficients to the real numbers, and verify
mean zero and positive definiteness of the second moment on the dual space.
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Walk

abbrev RealPoly := AddMonoidAlgebra ℝ Z

def body (P : RealPoly) := convexHull ℝ (vec '' (P.coeff.support : Set Z))

def returns (P : RealPoly) (m : ℕ) : ℝ := (P^m).coeff 0

def BGM (P : RealPoly) : Prop :=
  (∀ x, 0 ≤ P.coeff x) ∧ (∑ x ∈ P.coeff.support, P.coeff x) = 1 ∧
  (∀ x, P.coeff (-x) = P.coeff x) ∧ (0 : E) ∈ interior (body P) ∧
  (∑ x ∈ P.coeff.support, P.coeff x • vec x) = 0 ∧
  (∀ L : E →ₗ[ℝ] ℝ, L ≠ 0 → 0 < ∑ x ∈ P.coeff.support, P.coeff x * (L (vec x))^2)

variable {n : ℕ}

def embed : Poly →+* RealPoly := AddMonoidAlgebra.mapRingHom _ (Rat.castHom ℝ)

def W (b : Bits n) : RealPoly := embed (law b)

theorem coeff_embed (P : Poly) (x : Z) : (embed P).coeff x = (P.coeff x : ℝ) := rfl

theorem coeff_W (b : Bits n) (x : Z) : (W b).coeff x = ((law b).coeff x : ℝ) := rfl

theorem support_W (b : Bits n) : (W b).coeff.support = (law b).coeff.support := by
  ext x
  simp [Finsupp.mem_support_iff, coeff_W]

theorem body_W (b : Bits n) : body (W b) = newton (law b) := by
  rw [body, newton, support_W]

theorem returns_W (b c : Bits n) : returns (W b) = returns (W c) := by
  funext m
  simpa only [returns, W, ← map_pow, coeff_embed, period] using
    congrArg (fun a : ℚ => (a : ℝ)) (congrFun (same_period b c) m)

theorem mean_zero (b : Bits n) : (∑ x ∈ (W b).coeff.support, (W b).coeff x • vec x) = 0 := by
  rw [← neg_eq_self, ← sum_neg_distrib]
  have hs (x : Z) (hx : x ∈ (W b).coeff.support) : -x ∈ (W b).coeff.support := by
    simpa only [Finsupp.mem_support_iff, coeff_W, (symmetric b).2.2] using hx
  refine sum_nbij' Neg.neg Neg.neg hs hs (fun x _ => neg_neg x) (fun x _ => neg_neg x) ?_
  simp [coeff_W, (symmetric b).2.2]

theorem detects (L : E →ₗ[ℝ] ℝ) (hL : L ≠ 0) : ∃ l, L (base l) ≠ 0 := by
  by_contra! h
  refine hL (LinearMap.ext fun x => ?_)
  rw [← scale_reconstruct x]
  simp [map_sum, h]

theorem is_walk (b : Bits n) : BGM (W b) := by
  have hn (x : Z) : 0 ≤ (W b).coeff x := Rat.cast_nonneg.mpr ((symmetric b).1 x)
  refine ⟨hn, ?_, ?_, (body_W b).symm ▸ interior_zero b, mean_zero b, fun L hL => ?_⟩
  case refine_3 =>
    obtain ⟨l, hl⟩ := detects L hL
    have hm : pin - dir l ∈ (W b).coeff.support := by
      simpa [support_W, support_law] using basic_mem b l
    exact sum_pos' (fun x _ => mul_nonneg (hn x) (sq_nonneg _))
      ⟨_, hm, mul_pos (lt_of_le_of_ne (hn _) (Finsupp.mem_support_iff.mp hm).symm)
        (sq_pos_of_ne_zero hl)⟩
  · simp only [support_W, coeff_W, ← Rat.cast_sum, normalized, Rat.cast_one]
  · simp only [coeff_W, (symmetric b).2.2, implies_true]

end MirrorPeriods.Walk
