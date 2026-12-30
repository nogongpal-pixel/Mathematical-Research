import K3.Chart
import K3.FacetArea

/-! Area in the source and target coordinates of the partial Legendre
transform. All image formulas hold for arbitrary sets. -/
noncomputable section
open Posture Set MeasureTheory

namespace K3.ChartArea
open K3.Chart K3.FacetArea

def ycoord (y : Boundary) : ℝ × ℝ := (y 1, y 1 + (y 3 - y 2)/2)

private def affine (b : Plane) (M : Matrix (Fin 2) (Fin 2) ℝ) (p : Plane) : Plane :=
  b + Matrix.toLin' M p

private theorem affine_volume (D : Set Plane) (b : Plane) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hd : |M.det| = 1) : volume (affine b M '' D) = volume D := by
  have h : affine b M '' D = (fun x => b + x) '' (Matrix.toLin' M '' D) := by
    rw [image_image]
    rfl
  rw [h, shift_volume, volume.addHaar_image_linearMap, LinearMap.det_toLin', hd,
    ENNReal.ofReal_one, one_mul]

private def perm : Equiv.Perm (Fin 4) := Equiv.swap 0 3

private def shiftX : Plane := ![1/2,0]
private def matX : Matrix (Fin 2) (Fin 2) ℝ := !![-1/2,-1;1,0]
private def shiftY : Plane := ![0,1/2]
private def matY : Matrix (Fin 2) (Fin 2) ℝ := !![1,0;1/2,-1]

private def toPlane (p : ℝ × ℝ) : Plane := ![p.1, p.2]

private theorem plane_volume (D : Set (ℝ × ℝ)) :
    volume (toPlane '' D) = volume D := by
  have he : toPlane '' D = MeasurableEquiv.finTwoArrow ⁻¹' D := by
    ext z
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact hp
    · intro hz
      refine ⟨(z 0,z 1), hz, ?_⟩
      funext i
      fin_cases i <;> rfl
  rw [he]
  exact (volume_preserving_finTwoArrow ℝ).measure_preimage_emb
    MeasurableEquiv.finTwoArrow.measurableEmbedding D

private theorem x_affine {p : ℝ × ℝ} (h : good p.1 p.2) :
    coords perm (x p.1 p.2) = affine shiftX matX (toPlane p) := by
  funext i
  fin_cases i <;> norm_num [coords, affine, shiftX, matX, toPlane,
    Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    show perm 1 = 1 by decide, show perm 2 = 2 by decide, x_eq h, bary]
  ring

private theorem y_affine {z : Boundary} (h : z 0 = 0) :
    toPlane (ycoord z) = affine shiftY matY (proj z) := by
  have hz := z.sum_eq_one
  rw [Fin.sum_univ_four, h] at hz
  funext i
  fin_cases i <;> norm_num [ycoord, affine, shiftY, matY, toPlane, proj,
    Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  linarith only [hz]

theorem x_mass {D : Set (ℝ × ℝ)} (hd : ∀ p ∈ D, good p.1 p.2) :
    μ.real ((fun p : ℝ × ℝ => x p.1 p.2) '' D) = volume.real D / 2 := by
  let X := fun p : ℝ × ℝ => x p.1 p.2
  have hs : X '' D ⊆ SimplexBoundary.facet (perm 0) := by
    rintro _ ⟨p,hp,rfl⟩
    change x p.1 p.2 (perm 0) = 0
    rw [x_eq (hd p hp)]
    rfl
  have he : coords perm '' (X '' D) = affine shiftX matX '' (toPlane '' D) := by
    rw [image_image, image_image]
    exact image_congr fun _ hp => x_affine (hd _ hp)
  have hc := measure_coords perm hs
  rw [he, Measure.real, affine_volume _ _ _ (by norm_num [matX,Matrix.det_fin_two]),
    plane_volume] at hc
  change μ.real (X '' D) = (volume D).toReal / 2
  linarith only [hc]

theorem y_mass {A : Set Boundary} (ha : ∀ y ∈ A, y 0 = 0) :
    μ.real A = volume.real (ycoord '' A) / 2 := by
  have hs : A ⊆ SimplexBoundary.facet 0 := fun z hz => ha z hz
  have he : toPlane '' (ycoord '' A) = affine shiftY matY '' (proj '' A) := by
    rw [image_image, image_image]
    exact image_congr fun _ hz => y_affine (ha _ hz)
  have hc := base_area hs
  have ht := congrArg volume he
  rw [plane_volume, affine_volume _ _ _ (by norm_num [matY, Matrix.det_fin_two])] at ht
  rw [show volume.real (ycoord '' A) = volume.real (proj '' A) from congrArg _ ht, hc]
  ring

theorem mirror_mass (A : Set Boundary) : μ.real (mirror '' A) = μ.real A := by
  have h := mirror_preserves.measure_preimage_emb mirror.measurableEmbedding (mirror '' A)
  rw [preimage_image_eq _ mirror.injective] at h
  exact congrArg ENNReal.toReal h.symm

theorem ycoord_eq {u s : ℝ} (h : good u s) (hs : 0 ≤ s) :
    ycoord (y u s) = (v u s,a u s) := by
  simp only [ycoord, a, v, y_zero_left h hs, sub_zero, abs_of_nonneg ((y u s).nonneg 1)]

/-- In the upper half-chart the change from (u,s) to (v,a) preserves area. -/
theorem map_mass {D : Set (ℝ × ℝ)} (hd : ∀ p ∈ D, good p.1 p.2) (hs : ∀ p ∈ D, 0 ≤ p.2) :
    volume.real ((fun p : ℝ × ℝ => (v p.1 p.2, a p.1 p.2)) '' D) = volume.real D := by
  let X := fun p : ℝ × ℝ => x p.1 p.2
  have ht : ∀ z ∈ mirror '' (X '' D), z 0 = 0 := by
    rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
    exact y_zero_left (hd p hp) (hs p hp)
  have he : ycoord '' (mirror '' (X '' D)) =
      (fun p : ℝ × ℝ => (v p.1 p.2,a p.1 p.2)) '' D := by
    rw [image_image, image_image]
    exact image_congr fun p hp => ycoord_eq (hd p hp) (hs p hp)
  have h := y_mass ht
  rw [he, mirror_mass] at h
  exact (div_left_inj' (by norm_num : (2:ℝ) ≠ 0)).mp (h.symm.trans (x_mass hd))

private def permNeg : Equiv.Perm (Fin 4) := Equiv.swap 0 1
private def matNeg : Matrix (Fin 2) (Fin 2) ℝ := !![-1,0;1/2,-1]

private theorem neg_affine {u s : ℝ} (h : good u s) (hs : s ≤ 0) :
    toPlane (v u s, a u s) = affine shiftY matNeg (coords permNeg (y u s)) := by
  funext i
  fin_cases i <;> norm_num [a_eq h, v, y_zero_right h hs, coords, affine, shiftY, matNeg,
    toPlane, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    show permNeg 1 = 0 by decide, show permNeg 2 = 2 by decide]
  ring

theorem map_mass_nonpos {D : Set (ℝ × ℝ)} (hd : ∀ p ∈ D, good p.1 p.2) (hs : ∀ p ∈ D, p.2 ≤ 0) :
    volume.real ((fun p : ℝ × ℝ => (v p.1 p.2,a p.1 p.2)) '' D) = volume.real D := by
  let X := fun p : ℝ × ℝ => x p.1 p.2
  let T := fun p : ℝ × ℝ => (v p.1 p.2,a p.1 p.2)
  have ht : mirror '' (X '' D) ⊆ SimplexBoundary.facet (permNeg 0) := by
    rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
    exact y_zero_right (hd p hp) (hs p hp)
  have he : toPlane '' (T '' D) = affine shiftY matNeg ''
      (coords permNeg '' (mirror '' (X '' D))) := by
    simp only [image_image]
    exact image_congr fun p hp => neg_affine (hd p hp) (hs p hp)
  have hc := measure_coords permNeg ht
  have hv := congrArg volume he
  rw [plane_volume, affine_volume _ _ _ (by norm_num [matNeg, Matrix.det_fin_two])] at hv
  rw [mirror_mass] at hc
  change volume.real (T '' D) = _
  rw [show volume.real (T '' D) = volume.real (coords permNeg '' (mirror '' (X '' D))) from
    congrArg ENNReal.toReal hv, hc]
  change 2 * μ.real ((fun p : ℝ × ℝ => x p.1 p.2) '' D) = _
  rw [x_mass hd]
  ring

theorem slope_nonneg_iff {u s : ℝ} (h : good u s) : 0 ≤ v u s ↔ 0 ≤ s := by
  constructor
  · exact fun hv => le_of_not_gt fun hs => (v_neg h hs).not_ge hv
  · intro hs
    rw [v, y_zero_left h hs, sub_zero]
    exact (y u s).nonneg _

/-- The area identity holds across the fold as well. The measurable
half-planes split the outer measures even if D is not measurable. -/
theorem map_mass_all {D : Set (ℝ × ℝ)} (hd : ∀ p ∈ D, good p.1 p.2) :
    volume.real ((fun p : ℝ × ℝ => (v p.1 p.2,a p.1 p.2)) '' D) = volume.real D := by
  let T := fun p : ℝ × ℝ => (v p.1 p.2,a p.1 p.2)
  let R := {p : ℝ × ℝ | 0 ≤ p.2}
  let Q := {p : ℝ × ℝ | 0 ≤ p.1}
  have hr : MeasurableSet R := measurableSet_le measurable_const measurable_snd
  have hq : MeasurableSet Q := measurableSet_le measurable_const measurable_fst
  have hs (p : ℝ × ℝ) (hp : p ∈ D) : T p ∈ Q ↔ p ∈ R :=
    slope_nonneg_iff (hd p hp)
  have hi : T '' D ∩ Q = T '' (D ∩ R) := by
    ext z
    constructor
    · rintro ⟨⟨p,hp,rfl⟩,hz⟩
      exact ⟨p,⟨hp,(hs p hp).mp hz⟩,rfl⟩
    · rintro ⟨p,⟨hp,hr⟩,rfl⟩
      exact ⟨⟨p,hp,rfl⟩,(hs p hp).mpr hr⟩
  have ht : (T '' D) \ Q = T '' (D \ R) := by
    ext z
    constructor
    · rintro ⟨⟨p,hp,rfl⟩,hz⟩
      exact ⟨p,⟨hp,mt (hs p hp).mpr hz⟩,rfl⟩
    · rintro ⟨p,⟨hp,hr⟩,rfl⟩
      exact ⟨⟨p,hp,rfl⟩,mt (hs p hp).mp hr⟩
  have hk : IsCompact {p : ℝ × ℝ | good p.1 p.2} := isCompact_Icc.prod isCompact_Icc
  have hsub : D ⊆ {p : ℝ × ℝ | good p.1 p.2} := fun p hp => hd p hp
  have hT : Continuous T := v_cont.prodMk a_cont
  have finD : volume D ≠ ⊤ := measure_ne_top_of_subset hsub hk.measure_lt_top.ne
  have finT : volume (T '' D) ≠ ⊤ := measure_ne_top_of_subset (image_mono hsub)
    (hk.image hT).measure_lt_top.ne
  change volume.real (T '' D) = _
  rw [← measureReal_inter_add_sdiff hq finT, hi, ht,
    ← measureReal_inter_add_sdiff hr finD]
  exact congrArg₂ (· + ·)
    (map_mass (fun p hp => hd p hp.1) (fun _ hp => hp.2))
    (map_mass_nonpos (fun p hp => hd p hp.1) (fun _ hp => le_of_not_ge hp.2))

end K3.ChartArea
