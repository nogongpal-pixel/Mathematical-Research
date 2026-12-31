module

public import Mathlib.RingTheory.Polynomial.DegreeLT
public import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# A small-degree polynomial family gives an integer relation
-/

@[expose] public section
namespace MirrorPeriods.Index

open Polynomial

theorem relation {ι : Type} [Fintype ι] {d : ℕ} (p : ι → ℤ[X])
    (hp : ∀ i, (p i).natDegree ≤ d) (hc : d+1 < Fintype.card ι) :
    ∃ a : ι → ℤ, (∑ i, C (a i) * p i) = 0 ∧ ∃ i, a i ≠ 0 := by
  let v : ι → degreeLT ℤ (d+1) :=
    fun i => ⟨p i, mem_degreeLT.mpr (degree_le_natDegree.trans_lt
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le (hp i))))⟩
  have hr : Module.finrank ℤ (degreeLT ℤ (d+1)) = d+1 :=
    (Module.finrank_eq_card_basis (degreeLT.basis ℤ (d+1))).trans (Fintype.card_fin _)
  have hn : ¬LinearIndependent ℤ v :=
    fun h => hc.not_ge (h.fintype_card_le_finrank.trans_eq hr)
  obtain ⟨a,ha,hnz⟩ := Fintype.not_linearIndependent_iff.mp hn
  refine ⟨a, ?_, hnz⟩
  have he := congrArg (Submodule.subtype (degreeLT ℤ (d+1))) ha
  simpa only [map_sum, map_zero, map_smul, smul_eq_C_mul, Submodule.subtype_apply, v] using he

variable {h d x y z : ℤ}

/-- Existence of a multiplicative inverse modulo the common divisor h. -/
def InvertibleMod (h d : ℤ) := ∃ a : ℤ, d*a ≡ 1 [ZMOD h]

theorem InvertibleMod.mul (hx : InvertibleMod h x) (hy : InvertibleMod h y) :
    InvertibleMod h (x*y) := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  refine ⟨u*v, ?_⟩
  simpa only [mul_mul_mul_comm x y, mul_one] using hu.mul hv

theorem InvertibleMod.left (hm : InvertibleMod h (x*y)) : InvertibleMod h x := by
  obtain ⟨a, ha⟩ := hm
  exact ⟨y*a, by rwa [mul_assoc] at ha⟩

theorem InvertibleMod.congr (hm : InvertibleMod h x) (he : y ≡ x [ZMOD h]) :
    InvertibleMod h y := by
  obtain ⟨a, ha⟩ := hm
  exact ⟨a, (he.mul_right a).trans ha⟩

theorem InvertibleMod.pow (hm : InvertibleMod h x) (k : ℕ) :
    InvertibleMod h (x^k) := by
  obtain ⟨a, ha⟩ := hm
  exact ⟨a^k, by simpa only [mul_pow, one_pow] using ha.pow k⟩

theorem InvertibleMod.cancel (hm : InvertibleMod h x) (hy : h ∣ x*y) : h ∣ y := by
  obtain ⟨a, ha⟩ := hm
  have h1 := ((ha.mul_right y).dvd_iff).mp
  simpa using h1 (by rw [mul_right_comm]; exact dvd_mul_of_dvd_left hy _)

theorem mod_sum {ι : Type} {f g : ι → ℤ} (s : Finset ι)
    (hf : ∀ i, f i ≡ g i [ZMOD h]) :
    ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [ZMOD h] := by
  rw [Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun i _ => Int.modEq_iff_dvd.mp (hf i)

theorem eval_relation {ι : Type} [Fintype ι] {p : ι → ℤ[X]} {a : ι → ℤ}
    (he : ∑ i, C (a i) * p i = 0) {t : ℤ} {f : ι → ℤ}
    (hd : InvertibleMod h d) (hf : ∀ i, eval t (p i) ≡ d*f i [ZMOD h]) :
    h ∣ ∑ i, a i * f i := by
  have hz := congrArg (eval t) he
  simp only [eval_finsetSum, eval_mul, eval_C, eval_zero] at hz
  apply hd.cancel
  have ht := mod_sum Finset.univ fun i => (hf i).mul_left (a i)
  simpa only [hz, mul_left_comm _ d, ← Finset.mul_sum, Int.modEq_iff_dvd, sub_zero] using ht

end MirrorPeriods.Index
