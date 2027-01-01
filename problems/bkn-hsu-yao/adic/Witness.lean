/-
Model ID: GPT-6 (exact ID unavailable)
Failure of the explicit normalized integral test on an ambient compact open.
See CentralTwist.md for the external identification with the minimal Levi.
-/
import Integral

noncomputable section
namespace BKN.Five
open Filter Topology

def term (U : Set Space) (χ : Character) (Y Z : ℂ) (d : ℕ) (i : ℤ × ℤ) : ℂ :=
  (5:ℂ)^(i.1+i.2) * integral U χ d i.1 i.2 * Y^i.1 * Z^i.2

/-- First sum over all signed torus indices, then over all degrees.
    All sums are required to converge. The same Laurent polynomial must work
    for every nonzero Y,Z and all sufficiently small nonzero X. -/
def Passes (U : Set Space) (χ : Character) : Prop :=
  ∃ (s : Finset Expo) (p : Expo → ℂ),
    ∀ Y Z : ℂ, Y ≠ 0 → Z ≠ 0 → ∀ᶠ X : ℂ in 𝓝[≠] 0,
      ∃ (b : ℕ → ℂ) (z : ℂ), (∀ d, HasSum (term U χ Y Z d) (b d)) ∧
        HasSum (fun d => b d * X^d) z ∧ z * torusInverse χ X Y Z = laurent s p X Y Z

def signed (d : ℕ) (i : ℕ × ℕ) : ℤ × ℤ :=
  ((d:ℤ)-i.1, ((2*d:ℕ):ℤ)-i.2)

lemma signedInjective (d : ℕ) : Function.Injective (signed d) :=
  fun i j h =>
    Prod.ext (show i.1 = j.1 by unfold signed at h; simp only [Prod.mk.injEq] at h; omega)
      (show i.2 = j.2 by unfold signed at h; simp only [Prod.mk.injEq] at h; omega)

theorem signedSum (χ : Character) (Y Z : ℂ) (d : ℕ) :
    HasSum (term integralBox χ Y Z d) (torusShell (valueAtFive χ) Y Z d) :=
  let rect := Finset.range (2*d+1) ×ˢ Finset.range (4*d+1)
  let vanish (i : ℤ × ℤ) (hn : i ∉ rect.image (signed d)) :
      term integralBox χ Y Z d i = 0 :=
    let ho : 2*d < 2*i.1.natAbs+i.2.natAbs :=
      lt_of_not_ge fun he =>
        let k := ((d:ℤ)-i.1).toNat
        let l := (((2*d:ℕ):ℤ)-i.2).toNat
        let hk : k < 2*d+1 := by dsimp [k]; omega
        let hl : l < 4*d+1 := by dsimp [l]; omega
        let eq : signed d (k,l) = i := Prod.ext
          (by simp only [signed,k]; omega)
          (by simp only [signed,l]; omega)
        hn (Finset.mem_image.mpr ⟨(k,l), Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr hk, Finset.mem_range.mpr hl⟩, eq⟩)
    by simp only [term, integral_eq, outside d _ _ ho, Complex.ofReal_zero, mul_zero, zero_mul]
  let eq : (∑ i ∈ rect.image (signed d), term integralBox χ Y Z d i) =
      torusShell (valueAtFive χ) Y Z d := by
    rw [Finset.sum_image (signedInjective d).injOn]
    simp only [rect, Finset.sum_product, torusShell, term, signed, integral_eq, coeff,
      mul_assoc, mul_left_comm, mul_comm]
  eq ▸ hasSum_sum_of_ne_finset_zero vanish

theorem fails (χ : Character) : ¬ Passes integralBox χ :=
  fun ⟨s,p,H⟩ => noCharacter χ
    ⟨s,p,fun Y Z hY hZ => (H Y Z hY hZ).mono fun X ⟨_,z,hb,hs,he⟩ =>
      ⟨z,hs.congr_fun (fun d => congrArg (· * X^d) ((signedSum χ Y Z d).unique (hb d))),he⟩⟩

theorem witness : ∃ U : Set Space, IsCompact U ∧ IsOpen U ∧ ∀ χ : Character, ¬ Passes U χ :=
  ⟨integralBox, integralBox_compact, integralBox_open, fails⟩

end BKN.Five
#print axioms BKN.Five.witness
