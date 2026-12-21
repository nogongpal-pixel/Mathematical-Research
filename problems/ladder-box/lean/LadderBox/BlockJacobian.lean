import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Determinant

/-! Reduction of the determinant of a triangular coordinate change to its
moving block, retaining all derivatives in the other coordinates. -/
noncomputable section
namespace LadderBox.Ordered

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

def jac (f : X → X) (x : X) : ℝ := (fderiv ℝ f x).det

omit [FiniteDimensional ℝ X] in
theorem jac_comp {f g : X → X} {x : X} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g (f x)) :
    jac (g ∘ f) x = jac g (f x) * jac f x := by
  unfold jac
  rw [fderiv_comp x hg hf]
  exact LinearMap.det_comp _ _

theorem det_upper (f : X × Y →L[ℝ] X) :
    (f.prod (ContinuousLinearMap.snd ℝ X Y)).det =
      (f.comp (ContinuousLinearMap.inl ℝ X Y)).det := by
  classical
  let a := Module.Free.chooseBasis ℝ X
  let b := Module.Free.chooseBasis ℝ Y
  let A := (f.comp (ContinuousLinearMap.inl ℝ X Y)).toLinearMap
  let B := (f.comp (ContinuousLinearMap.inr ℝ X Y)).toLinearMap
  let T := (f.prod (ContinuousLinearMap.snd ℝ X Y)).toLinearMap
  have ht : LinearMap.toMatrix (a.prod b) (a.prod b) T =
      Matrix.fromBlocks (LinearMap.toMatrix a a A) (LinearMap.toMatrix b a B) 0
        (LinearMap.toMatrix b b (LinearMap.id : Y →ₗ[ℝ] Y)) := by
    ext (i | i) (j | j) <;> simp [LinearMap.toMatrix_apply, T, A, B]
    simp [Finsupp.single_apply, Matrix.one_apply, eq_comm]
  change LinearMap.det T = LinearMap.det A
  rw [← LinearMap.det_toMatrix (a.prod b), ht, Matrix.det_fromBlocks_zero₂₁,
    LinearMap.det_toMatrix, LinearMap.det_toMatrix, LinearMap.det_id, mul_one]

theorem det_lower (f : X × Y →L[ℝ] Y) :
    ((ContinuousLinearMap.fst ℝ X Y).prod f).det =
      (f.comp (ContinuousLinearMap.inr ℝ X Y)).det := by
  classical
  let a := Module.Free.chooseBasis ℝ X
  let b := Module.Free.chooseBasis ℝ Y
  let A := (f.comp (ContinuousLinearMap.inl ℝ X Y)).toLinearMap
  let B := (f.comp (ContinuousLinearMap.inr ℝ X Y)).toLinearMap
  let T := ((ContinuousLinearMap.fst ℝ X Y).prod f).toLinearMap
  have ht : LinearMap.toMatrix (a.prod b) (a.prod b) T =
      Matrix.fromBlocks (LinearMap.toMatrix a a (LinearMap.id : X →ₗ[ℝ] X)) 0
        (LinearMap.toMatrix a b A) (LinearMap.toMatrix b b B) := by
    ext (i | i) (j | j) <;> simp [LinearMap.toMatrix_apply, T, A, B]
    simp [Finsupp.single_apply, Matrix.one_apply, eq_comm]
  change LinearMap.det T = LinearMap.det B
  rw [← LinearMap.det_toMatrix (a.prod b), ht, Matrix.det_fromBlocks_zero₁₂,
    LinearMap.det_toMatrix, LinearMap.det_toMatrix, LinearMap.det_id, one_mul]

theorem jac_upper {f : X × Y → X} {x : X} {y : Y}
    (hf : DifferentiableAt ℝ f (x,y)) :
    jac (fun p => (f p, p.2)) (x,y) = jac (fun u => f (u,y)) x := by
  have hf' := hf.hasFDerivAt
  have ha : HasFDerivAt (fun u => f (u,y))
      ((fderiv ℝ f (x,y)).comp (ContinuousLinearMap.inl ℝ X Y)) x :=
    hf'.comp x ((hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _))
  unfold jac
  rw [(hf'.prodMk hasFDerivAt_snd).fderiv, ha.fderiv, det_upper]

theorem jac_lower {f : X × Y → Y} {x : X} {y : Y}
    (hf : DifferentiableAt ℝ f (x,y)) :
    jac (fun p => (p.1, f p)) (x,y) = jac (fun u => f (x,u)) y := by
  have hf' := hf.hasFDerivAt
  have hb : HasFDerivAt (fun u => f (x,u))
      ((fderiv ℝ f (x,y)).comp (ContinuousLinearMap.inr ℝ X Y)) y :=
    hf'.comp y ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
  unfold jac
  rw [(hasFDerivAt_fst.prodMk hf').fderiv, hb.fderiv, det_lower]

theorem jac_prod {f : X → X} {g : Y → Y} {x : X} {y : Y}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g y) :
    jac (Prod.map f g) (x,y) = jac f x * jac g y := by
  unfold jac
  rw [(HasFDerivAt.prodMap (x,y) hf.hasFDerivAt hg.hasFDerivAt).fderiv]
  exact LinearMap.det_prodMap (fderiv ℝ f x).toLinearMap (fderiv ℝ g y).toLinearMap

end LadderBox.Ordered
