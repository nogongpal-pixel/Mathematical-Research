import K3.Partial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The second rectangle identity follows by evaluating the same four
corner values of the partial Legendre transform in the two orders. -/
noncomputable section
open Set MeasureTheory
namespace K3.Partial

variable {x y u v : ℝ}

private theorem row_cont {f : ℝ → ℝ → ℝ}
    (hc : ContinuousOn (fun z : ℝ × ℝ => f z.1 z.2) (I ×ˢ band width))
    (hx : x ∈ I) (h : Icc u v ⊆ band width) : ContinuousOn (f x) (Icc u v) :=
  hc.comp ((continuous_const.prodMk continuous_id).continuousOn) (fun _ hw => ⟨hx,h hw⟩)

private theorem col_cont {f : ℝ → ℝ → ℝ}
    (hc : ContinuousOn (fun z : ℝ × ℝ => f z.1 z.2) (I ×ˢ band width))
    (hu : u ∈ band width) (h : Icc x y ⊆ I) : ContinuousOn (fun p => f p u) (Icc x y) :=
  hc.comp ((continuous_id.prodMk continuous_const).continuousOn) (fun _ hw => ⟨h hw,hu⟩)

/-- This identity also holds on rectangles meeting the chart boundary.
Only the derivative on each open interval enters the fundamental theorem. -/
theorem second_closed (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1/8)
    (hu : -width ≤ u) (huv : u ≤ v) (hv : v ≤ width) :
    (∫ q in u..v, S y q - S x q) = -(∫ p in x..y, normal p v - normal p u) := by
  have X : Icc x y ⊆ I := Icc_subset_Icc hx hy
  have Y : Icc u v ⊆ band width := Icc_subset_Icc hu hv
  have X₀ := X (left_mem_Icc.mpr hxy)
  have X₁ := X (right_mem_Icc.mpr hxy)
  have Y₀ := Y (left_mem_Icc.mpr huv)
  have Y₁ := Y (right_mem_Icc.mpr huv)
  have H : (∫ q in u..v, S y q - S x q) =
      (W x v - W y v) - (W x u - W y u) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun q => W x q - W y q) huv
      ((row_cont W_cont X₀ Y).sub (row_cont W_cont X₁ Y)) ?_ ?_
    · intro q hq
      have hq' : q ∈ Ioo (-width) width := ⟨hu.trans_lt hq.1,hq.2.trans_le hv⟩
      change HasDerivAt _ (S y q - S x q) q
      rw [show S y q - S x q = -S x q - -S y q by ring]
      exact (W_v X₀ hq').sub (W_v X₁ hq')
    · exact ((row_cont S_cont X₁ Y).sub (row_cont S_cont X₀ Y)).intervalIntegrable_of_Icc huv
  have K : (∫ p in x..y, normal p v - normal p u) =
      (W y v - W y u) - (W x v - W x u) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun p => W p v - W p u) hxy
      ((col_cont W_cont Y₁ X).sub (col_cont W_cont Y₀ X)) ?_ ?_
    · intro p hp
      have hp' : p ∈ Ioo (0:ℝ) (1/8) := ⟨hx.trans_lt hp.1,hp.2.trans_le hy⟩
      exact (W_u hp' Y₁).sub (W_u hp' Y₀)
    · exact ((col_cont normal_cont Y₁ X).sub
        (col_cont normal_cont Y₀ X)).intervalIntegrable_of_Icc hxy
  rw [H,K]
  ring

theorem second (hx : 0 < x) (hxy : x ≤ y) (hy : y < 1/8)
    (hu : -width < u) (huv : u ≤ v) (hv : v < width) :
    (∫ q in u..v, S y q - S x q) = -(∫ p in x..y, normal p v - normal p u) :=
  second_closed hx.le hxy hy.le hu.le huv hv.le

end K3.Partial
