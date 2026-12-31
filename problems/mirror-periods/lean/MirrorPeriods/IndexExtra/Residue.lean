module

public import MirrorPeriods.IndexExtra.Frames

/-!
# Residue equivariance, grading invariance and the projective character
-/

@[expose] public section
namespace MirrorPeriods.Index

open Matrix

variable {n : ℕ} {x y : Cone n} {A : Rows n} {f : Coord n → ℂˣ} {c : ℂˣ}

noncomputable def pushRows (f : Coord n → ℂˣ) (A : Rows n) : Rows n :=
  Matrix.of fun i => translate f (A i)

theorem pushRows_det (f : Coord n → ℂˣ) (A : Rows n) :
    (pushRows f A).det = (actionMatrix f).det * A.det := by
  rw [actionMatrix,det_diagonal]
  exact det_mul_row (fun i => (f i:ℂ)) A

theorem TangentRows.translate (h : TangentRows x A) (hf : Homogeneous f c)
    (hy : y.coord = translate f x.coord) : TangentRows y (pushRows f A) := by
  intro i
  change differential y.coord (MirrorPeriods.Index.translate f (A i)) = 0
  rw [hy,hf.derivative,h i,mul_zero]

theorem push_frame (hy : y.coord = translate f x.coord) (N : Ambient n) (A : Rows n) :
    frame y (pushRows f A) (translate f N) = pushRows f (frame x A N) := by
  ext i j
  by_cases he : i=eulerRow n
  · rw [he,frame_euler,hy,euler_translate]
    change _ = translate f (frame x A N (eulerRow n)) j
    rw [frame_euler]
  by_cases hn : i=normalRow n
  · rw [hn,frame_normal]
    change _ = translate f (frame x A N (normalRow n)) j
    rw [frame_normal]
  rw [frame_other _ _ _ he hn]
  change _ = translate f (frame x A N i) j
  rw [frame_other _ _ _ he hn]; rfl

/-- The determinant in the numerator and the equation scalar in the denominator. -/
theorem residue_transform (h : TangentRows x A) (hf : Homogeneous f c)
    (hy : y.coord = translate f x.coord) :
    (c:ℂ) * residue y (pushRows f A) = (actionMatrix f).det * residue x A := by
  have hd := frame_det (h.translate hf hy) (translate f (normal x))
  have hv : differential y.coord (translate f (normal x)) = c := by
    rw [hy,hf.derivative,normal_deriv,mul_one]
  rw [push_frame hy,pushRows_det,hv] at hd
  exact hd.symm

theorem residue_grading (h : TangentRows x A) (z : ℂˣ) :
    residue (z • x) (pushRows (scaleFactor z) A) = residue x A := by
  have ht := residue_transform (y := z • x) h (scale_homogeneous n z) rfl
  rw [scale_det] at ht
  exact mul_left_cancel₀ (Units.ne_zero _) ht

/-- The pullback of the weighted volume residue is multiplication by χ. -/
theorem residue_diagonal (h : TangentRows x A) (g : Diagonal n) :
    residue (g • x) (pushRows (actionFactor g.val) A) = (chi n (project n g):ℂ) * residue x A := by
  have ht := residue_transform (y := g • x) h (diag_homogeneous g) rfl
  simpa only [Units.val_one,one_mul,diagonal_det] using ht

open Finset

/-- Arbitrary simultaneous changes of the tangent lifts by Euler vectors. -/
theorem residue_lifts {B : Rows n}
    (h : ∀ i, ∃ c : ℂ, B i = A i + c • eulerVector x.coord) :
    residue x B = residue x A := by
  let splice (s : Finset (Coord n)) := Matrix.of fun i => if i ∈ s then B i else A i
  have hs (s : Finset (Coord n)) : residue x (splice s) = residue x A := by
    induction s using Finset.induction_on with
    | empty =>
      have h0 : splice ∅ = A := by ext; simp [splice]
      rw [h0]
    | insert i s hi ih =>
      obtain ⟨c,hc⟩ := h i
      have h1 : splice (insert i s) = (splice s).updateRow i
          (splice s i + c • eulerVector x.coord) := by
        ext j k
        by_cases hji : j=i
        · subst j; simp [splice,updateRow_apply,hi,hc]
        simp [splice,updateRow_apply,hji]
      rw [h1,residue_horizontal,ih]
  have hu : splice univ = B := by ext; simp [splice]
  rw [← hu]; exact hs _

end MirrorPeriods.Index
