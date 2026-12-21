import LadderBox.CurrentJacobian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Smoothness of the forward map follows from the inverse function theorem. -/
noncomputable section
namespace LadderBox.Ordered
open Filter Topology
open scoped ContDiff

theorem encode_smooth {n : ℕ} {p : P n} (hp : p ∈ positive n) :
    ContDiffAt ℝ ∞ encode p := by
  let u := encode p
  have hu : u ∈ region n := encode_maps hp
  have hpu : decode u = p := decode_encode hp
  have hm : IsUnit (chainMatrix p).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (chain_isUnit (Q_off hp.2.2.1) (Q_rows_pos hp.1 hp.2.1 hp.2.2.1 hp.2.2.2))
  let L := (fderiv ℝ decode u).toLinearMap
  have hd : IsUnit L.det := by
    apply isUnit_iff_ne_zero.mpr
    change jac decode u ≠ 0
    intro hz
    have hj := decode_jac hu
    rw [hz, abs_zero, hpu] at hj
    exact pow_ne_zero 2 hm.ne_zero hj.symm
  have hl := (LinearMap.isUnit_iff_isUnit_det L).mpr hd
  let e := (LinearEquiv.ofBijective L ((Module.End.isUnit_iff L).mp hl)).toContinuousLinearEquiv
  have hf : HasFDerivAt decode (e : P n →L[ℝ] P n) u := (decode_strict hu).hasFDerivAt
  have hs := decode_smooth hu
  have hn : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  have he : ∀ᶠ v in 𝓝 u, encode (decode v) = v := by
    filter_upwards [(region_open n).mem_nhds hu] with v hv
    exact encode_decode hv
  have hi := (hs.hasStrictFDerivAt' hf hn).localInverse_unique (g := encode) he
  rw [← hpu]
  exact (hs.to_localInverse hf hn).congr_of_eventuallyEq hi

end LadderBox.Ordered
