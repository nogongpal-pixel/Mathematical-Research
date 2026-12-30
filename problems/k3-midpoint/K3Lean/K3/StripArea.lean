import K3.FacetArea

/-! Uniform area bound for two independent affine strips. The defining
directions lie in one primal facet. The target may meet all four facets. -/
noncomputable section
open Posture MeasureTheory Set
open scoped ENNReal
namespace K3.StripArea
open K3.FacetArea

variable {a b c u : Boundary}

/-- The linear part of the restriction to one target facet. -/
def matrix (τ : Equiv.Perm (Fin 4)) (a b c : Boundary) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![2 * ((a (τ 1) - b (τ 1)) - (a (τ 3) - b (τ 3))),
     2 * ((a (τ 2) - b (τ 2)) - (a (τ 3) - b (τ 3)));
     2 * ((c (τ 1) - b (τ 1)) - (c (τ 3) - b (τ 3))),
     2 * ((c (τ 2) - b (τ 2)) - (c (τ 3) - b (τ 3)))]

theorem fourth (τ : Equiv.Perm (Fin 4)) (hu : u (τ 0) = 0) :
    u (τ 3) = 1 - u (τ 1) - u (τ 2) := by
  have h := (Equiv.sum_comp τ u).trans u.sum_eq_one
  rw [Fin.sum_univ_four, hu] at h
  linarith only [h]



theorem apply_matrix (τ : Equiv.Perm (Fin 4)) (a b c : Boundary) (hu : u (τ 0) = 0) :
    Matrix.toLin' (matrix τ a b c) (coords τ u) =
      ![pairing a u - pairing b u - 2 * (a (τ 3) - b (τ 3)),
        pairing c u - pairing b u - 2 * (c (τ 3) - b (τ 3))] := by
  have h (x : Boundary) : pairing x u =
      2 * (x (τ 1) * u (τ 1) + x (τ 2) * u (τ 2) +
        x (τ 3) * (1 - u (τ 1) - u (τ 2))) := by
    unfold pairing
    rw [← Equiv.sum_comp τ (fun i => x i * u i), Fin.sum_univ_four, hu, fourth τ hu]
    ring
  funext i
  fin_cases i <;>
    norm_num [matrix, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, coords, h] <;>
    ring

def chartPerm (σ : Equiv.Perm (Fin 4)) (i : Fin 4) := σ * Equiv.swap 0 i

theorem determinant (σ : Equiv.Perm (Fin 4)) (i : Fin 4)
    (ha : a (σ 0) = 0) (hb : b (σ 0) = 0) (hc : c (σ 0) = 0) :
    LinearMap.det (Matrix.toLin' (matrix (chartPerm σ i) a b c)) =
      (if i = 0 then 12 else 4) * det (coords σ b) (coords σ a) (coords σ c) := by
  rw [LinearMap.det_toLin', Matrix.det_fin_two]
  fin_cases i <;>
    norm_num [matrix, chartPerm, Equiv.swap_apply_def, det, coords, fourth σ ha,
      fourth σ hb, fourth σ hc, ha, hb, hc] <;> ring


def box (p q r s : ℝ) : Set Plane := Icc ![p-r,q-s] ![p+r,q+s]

theorem box_area (p q : ℝ) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    volume.real (box p q r s) = 4 * r * s := by
  rw [Measure.real, box, Real.volume_Icc_pi, Fin.prod_univ_two, ENNReal.toReal_mul]
  norm_num only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show p + r - (p - r) = 2 * r by ring, show q + s - (q - s) = 2 * s by ring,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
  ring

theorem in_box {x y p q r s : ℝ} (f g : ℝ)
    (hx : |x-p| ≤ r) (hy : |y-q| ≤ s) :
    ![x-f,y-g] ∈ box (p-f) (q-g) r s := by
  rw [abs_le] at hx hy
  constructor <;> intro i <;> fin_cases i <;> norm_num <;> linarith only [hx,hy]

def region (a b c : Boundary) (p q r s : ℝ) : Set Boundary :=
  {u | |pairing a u - pairing b u - p| ≤ r ∧ |pairing c u - pairing b u - q| ≤ s}

/-- Facet by facet, change variables to the two cost differences. -/
theorem on_facet (τ : Equiv.Perm (Fin 4)) (a b c : Boundary)
    (p q : ℝ) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    |LinearMap.det (Matrix.toLin' (matrix τ a b c))| *
      (2 * μ.real (region a b c p q r s ∩ SimplexBoundary.facet (τ 0))) ≤ 4 * r * s := by
  let S := region a b c p q r s ∩ SimplexBoundary.facet (τ 0)
  let F := Matrix.toLin' (matrix τ a b c)
  let P := p - 2 * (a (τ 3) - b (τ 3))
  let Q := q - 2 * (c (τ 3) - b (τ 3))
  have sub : F '' (coords τ '' S) ⊆ box P Q r s := by
    rintro _ ⟨_,⟨u,⟨⟨hp,hq⟩,hu⟩,rfl⟩,rfl⟩
    unfold F
    rw [apply_matrix τ a b c hu]
    exact in_box _ _ hp hq
  have h := measureReal_mono (μ := volume) sub
    (show volume (box P Q r s) ≠ ∞ from isCompact_Icc.measure_lt_top.ne)
  rw [box_area P Q hr hs, Measure.real, volume.addHaar_image_linearMap,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)] at h
  rw [← measure_coords τ inter_subset_right]
  exact h


/-- The face with the same omitted index contributes at most one sixth
of the normalized rectangle bound. Each other face contributes one half. -/
theorem scaled_upper (σ : Equiv.Perm (Fin 4))
    (ha : a (σ 0) = 0) (hb : b (σ 0) = 0) (hc : c (σ 0) = 0)
    (p q : ℝ) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    3 * |det (coords σ b) (coords σ a) (coords σ c)| *
      μ.real (region a b c p q r s) ≤ 5 * r * s := by
  let S := region a b c p q r s
  let A := fun i => S ∩ SimplexBoundary.facet (σ i)
  have hsub : S ⊆ ⋃ i, A i := by
    intro y hy
    obtain ⟨i,hi⟩ := y.exists_eq_zero
    obtain ⟨j,rfl⟩ := σ.surjective i
    exact mem_iUnion.mpr ⟨j,hy,hi⟩
  have he : S = ⋃ i, A i := Subset.antisymm hsub (iUnion_subset fun _ => inter_subset_left)
  have h := measureReal_iUnion_fintype_le (μ := μ) A
  rw [← he] at h
  let D := det (coords σ b) (coords σ a) (coords σ c)
  have H (i : Fin 4) : (if i = 0 then 12 else 4) * |D| * (2 * μ.real (A i)) ≤ 4 * r * s := by
    have H := on_facet (chartPerm σ i) a b c p q hr hs
    rw [determinant σ i ha hb hc, abs_mul,
      abs_of_pos (show (0:ℝ) < (if i = 0 then 12 else 4) by split <;> norm_num),
      show chartPerm σ i 0 = σ i by simp [chartPerm]] at H
    exact H
  have h₀ := H 0
  have h₁ := H 1
  have h₂ := H 2
  have h₃ := H 3
  norm_num at h₀ h₁ h₂ h₃
  rw [Fin.sum_univ_four] at h
  refine (mul_le_mul_of_nonneg_left h (show 0 ≤ 3 * |D| by positivity)).trans ?_
  linarith only [h₀,h₁,h₂,h₃]

theorem upper (σ : Equiv.Perm (Fin 4)) {a b c : Boundary}
    (ha : a (σ 0) = 0) (hb : b (σ 0) = 0) (hc : c (σ 0) = 0)
    (hd : det (coords σ b) (coords σ a) (coords σ c) ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ p q r s : ℝ, 0 < r → 0 < s →
    μ.real {u : Boundary | |pairing a u - pairing b u - p| ≤ r ∧
      |pairing c u - pairing b u - q| ≤ s} ≤ C * r * s := by
  let D := det (coords σ b) (coords σ a) (coords σ c)
  have hD : 0 < |D| := abs_pos.mpr hd
  refine ⟨5 / (3 * |D|), by positivity, fun p q r s hr hs => ?_⟩
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
  exact scaled_upper σ ha hb hc p q hr.le hs.le

/-- Every nontrivial segment in a facet has a vertex off its line. -/
theorem exists_third (σ : Equiv.Perm (Fin 4)) {a b : Boundary}
    (ha : a (σ 0) = 0) (hb : b (σ 0) = 0) (hne : a ≠ b) :
    ∃ c : Boundary, c (σ 0) = 0 ∧ det (coords σ b) (coords σ a) (coords σ c) ≠ 0 := by
  by_contra! h
  have hv (i : Fin 4) (hi : i ≠ 0) :=
    h (SimplexBoundary.vertex (σ i)) (SimplexBoundary.vertex_mem_facet (σ.injective.ne hi))
  have h₁ := hv 1 (by decide)
  have h₂ := hv 2 (by decide)
  have h₃ := hv 3 (by decide)
  norm_num [det, coords, SimplexBoundary.vertex_apply, Pi.single_apply] at h₁ h₂ h₃
  have hx : a (σ 1) = b (σ 1) := by linarith only [h₂,h₃]
  have hy : a (σ 2) = b (σ 2) := by linarith only [h₁,h₃]
  apply hne
  ext m
  obtain ⟨m,rfl⟩ := σ.surjective m
  fin_cases m
  · exact ha.trans hb.symm
  · exact hx
  · exact hy
  · simp [fourth σ ha, fourth σ hb, hx, hy]

end K3.StripArea

