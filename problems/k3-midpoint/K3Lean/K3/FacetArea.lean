import K3.ConeInterfaces
import Mathlib.MeasureTheory.Measure.Haar.Unique

open MeasureTheory Posture Set MeasureTheory.Measure
open scoped NNReal ENNReal
noncomputable section
namespace K3.FacetArea

abbrev Plane := Fin 2 → ℝ
local instance areaCard : Fact (3 ≤ Fintype.card (Fin 4)) := ⟨by decide⟩

def chart (u : Plane) : Ambient := ![0,u 0,u 1,1-u 0-u 1]

def proj (y : Boundary) : Plane := ![y 1,y 2]

def T : Set Plane := {u | 0 ≤ u 0 ∧ 0 ≤ u 1 ∧ u 0 + u 1 ≤ 1}

theorem chart_lip : LipschitzWith 2 chart := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  norm_num only [NNReal.coe_ofNat]
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  have h0 := dist_le_pi_dist x y 0
  have h1 := dist_le_pi_dist x y 1
  rw [Real.dist_eq] at h0 h1 ⊢
  have hp := @dist_nonneg Plane _ x y
  fin_cases i <;> norm_num [chart, abs_le] <;> constructor <;>
    linarith only [abs_le.mp h0, abs_le.mp h1, hp]

theorem chart_inj : Function.Injective chart := by
  intro x y h
  funext i
  fin_cases i
  · exact congrFun h 1
  · exact congrFun h 2

def area : Measure Plane := (μH[2] : Measure Ambient).comap chart

theorem area_apply (S : Set Plane) : area S = μH[2] (chart '' S) :=
  (chart_lip.continuous.measurableEmbedding chart_inj).comap_apply _ _

theorem plane_volume : (μH[2] : Measure Plane) = volume := by
  simpa using (hausdorffMeasure_pi_real (ι := Fin 2))

local instance areaFinite : IsFiniteMeasureOnCompacts area where
  lt_top_of_isCompact := by
    intro K hK
    rw [area_apply]
    refine (chart_lip.hausdorffMeasure_image_le (d := 2) (by norm_num) _).trans_lt ?_
    rw [plane_volume]
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (by simp))
      hK.measure_lt_top

theorem chart_add (a x : Plane) : chart (a + x) = chart a - chart 0 + chart x := by
  funext i
  fin_cases i <;> norm_num [chart]; ring

local instance areaInvariant : area.IsAddLeftInvariant where
  map_add_left_eq_self := by
    intro a
    ext S hS
    rw [Measure.map_apply (show Measurable (fun x => a + x) from measurable_const.add measurable_id) hS, area_apply, area_apply]
    have hset : chart '' ((fun x => a + x) ⁻¹' S) =
        (fun z => chart 0 - chart a + z) '' (chart '' S) := by
      ext z
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨_, ⟨a+x,hx,rfl⟩, by rw [chart_add]; abel_nf⟩
      · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
        refine ⟨x-a, by simpa only [Set.mem_preimage, add_sub_cancel] using hx, ?_⟩
        have ht := chart_add a (x-a)
        rw [add_sub_cancel] at ht
        rw [ht]
        abel_nf
    rw [hset, (isometry_add_left _).hausdorffMeasure_image (Or.inl (by norm_num))]

theorem area_haar : area = area.addHaarScalarFactor volume • volume :=
  isAddLeftInvariant_eq_smul_of_innerRegular area volume

theorem shift_volume (a : Plane) (S : Set Plane) : volume ((fun x => a + x) '' S) = volume S := by
  rw [← plane_volume, (isometry_add_left _).hausdorffMeasure_image (Or.inl (by norm_num))]

theorem reflect_volume (S : Set Plane) : volume ((fun x => (1:Plane) - x) '' S) = volume S := by
  have hi : Isometry (fun x => (1:Plane) - x) :=
    Isometry.of_dist_eq fun x y => by rw [dist_comm x y, dist_eq_norm, dist_eq_norm]; congr 1; abel_nf
  rw [← plane_volume, hi.hausdorffMeasure_image (Or.inl (by norm_num))]

theorem flat_null (f : Plane →ₗ[ℝ] ℝ) (a : Plane) (hne : f ≠ 0) :
    volume {x | f x = f a} = 0 := by
  have hsub : {x : Plane | f x = f a} ⊆ (fun z => a + z) '' (LinearMap.ker f : Set Plane) := by
    intro x hx
    exact ⟨x-a, LinearMap.mem_ker.mpr (by rw [map_sub, sub_eq_zero]; exact hx), add_sub_cancel _ _⟩
  exact measure_mono_null hsub (by rw [shift_volume, volume.addHaar_submodule _ (by
    rwa [Ne, LinearMap.ker_eq_top])])

theorem hypotenuse_null : volume {x : Plane | x 0 + x 1 = 1} = 0 := by
  let f : Plane →ₗ[ℝ] ℝ := (LinearMap.proj (0 : Fin 2) : Plane →ₗ[ℝ] ℝ) + LinearMap.proj (1 : Fin 2)
  have ha : f ![0,1] = 1 := by simp [f]
  have hn : f ≠ 0 := fun he => by rw [he] at ha; exact zero_ne_one ha
  have h := flat_null f ![0,1] hn
  rw [ha] at h
  exact h

theorem measurable_T : MeasurableSet T :=
  ((isClosed_le continuous_const (continuous_apply (0 : Fin 2))).inter
    ((isClosed_le continuous_const (continuous_apply (1 : Fin 2))).inter
      (isClosed_le ((continuous_apply (0 : Fin 2)).add (continuous_apply (1 : Fin 2)))
        continuous_const))).measurableSet

theorem square_halves :
    (fun x => (1:Plane) - x) '' T ∪ T = Icc (0 : Plane) 1 := by
  ext x
  constructor
  · rintro (⟨u,hu,rfl⟩ | hu)
    · rcases hu with ⟨hu,hv,hs⟩
      constructor <;> intro i <;> fin_cases i <;> simp <;> linarith
    · rcases hu with ⟨hu,hv,hs⟩
      constructor <;> intro i <;> fin_cases i <;> simp <;> linarith
  · rintro ⟨h0,h1⟩
    by_cases h : x 0 + x 1 ≤ 1
    · exact Or.inr ⟨h0 0,h0 1,h⟩
    · refine Or.inl ⟨1-x, ⟨sub_nonneg.mpr (h1 0),sub_nonneg.mpr (h1 1), ?_⟩,
        sub_sub_cancel _ _⟩
      simp
      linarith

theorem triangle_measure : volume T + volume T = 1 := by
  have hz : volume (((fun x => (1 : Plane) - x) '' T) ∩ T) = 0 := by
    refine measure_mono_null ?_ hypotenuse_null
    rintro _ ⟨⟨x, hx, rfl⟩, hz⟩
    have ha := hz.2.2
    change (1:Plane) _ - x 0 + ((1:Plane) _ - x 1) ≤ 1 at ha
    change (1-x 0) + (1-x 1) = 1
    simp at ha
    linarith [hx.2.2]
  have ht := measure_union_add_inter (μ := volume) ((fun x => (1 : Plane) - x) '' T) measurable_T
  rw [square_halves, hz, add_zero, reflect_volume, Real.volume_Icc_pi] at ht
  simpa using ht.symm

theorem triangle_volume : volume.real T = 1/2 := by
  have hf : volume T ≠ ∞ :=
    (lt_of_le_of_lt ((le_self_add).trans_eq triangle_measure) ENNReal.one_lt_top).ne
  have hu := congrArg ENNReal.toReal triangle_measure
  rw [ENNReal.toReal_add hf hf, ENNReal.toReal_one] at hu
  unfold Measure.real
  linarith

theorem chart_proj {y : Boundary} (hy : y ∈ SimplexBoundary.facet 0) :
    chart (proj y) = ⇑y := by
  have h0 : y 0 = 0 := hy
  have hsum := y.sum_eq_one
  norm_num [Fin.sum_univ_succ] at hsum
  funext i
  fin_cases i <;> norm_num [chart, proj] <;> linarith only [h0,hsum]

theorem proj_facet : proj '' SimplexBoundary.facet 0 = T := by
  ext u
  constructor
  · rintro ⟨y,_,rfl⟩
    refine ⟨y.nonneg 1, y.nonneg 2, ?_⟩
    have hsum := y.sum_eq_one
    norm_num [Fin.sum_univ_succ] at hsum
    change y 1 + y 2 ≤ 1
    linarith only [hsum,y.nonneg 0,y.nonneg 3]
  · rintro ⟨h0,h1,hs⟩
    have h : chart u ∈ simplexBoundary (Fin 4) := by
      refine ⟨⟨fun i => ?_, ?_⟩, ⟨0, rfl⟩⟩
      · fin_cases i <;> norm_num [chart] <;> linarith
      · norm_num [Fin.sum_univ_succ, chart]
    refine ⟨SimplexBoundary.mk _ h, rfl, ?_⟩
    funext i
    fin_cases i <;> rfl

def ratio : ℝ := ((μH[2] (univ : Set Boundary))⁻¹).toReal * area.addHaarScalarFactor volume

theorem ratio_proj {S : Set Boundary} (hs : S ⊆ SimplexBoundary.facet 0) :
    μ.real S = ratio * volume.real (proj '' S) := by
  have hf : (fun y : Boundary => (y : Ambient)) '' S = chart '' (proj '' S) := by
    rw [Set.image_image]
    exact image_congr fun _ hy => (chart_proj (hs hy)).symm
  have hd : ((Fintype.card (Fin 4) : ℝ) - 2) = 2 := by norm_num
  unfold Measure.real ratio
  rw [μ, uniformMeasure, hd, Measure.smul_apply, smul_eq_mul,
    ← hausdorffMeasure_image_coe (by norm_num : (0:ℝ) ≤ 2) S, hf, ← area_apply]
  conv_lhs => rw [area_haar, Measure.smul_apply]
  simp [ENNReal.toReal_mul, mul_assoc]

theorem ratio_eq : ratio = 1/2 := by
  have h := ratio_proj (S := SimplexBoundary.facet 0) Subset.rfl
  rw [proj_facet, triangle_volume, Measure.real, μ, uniformMeasure_facet] at h
  norm_num at h
  linarith only [h]

theorem base_area {S : Set Boundary} (hs : S ⊆ SimplexBoundary.facet 0) :
    volume.real (proj '' S) = 2 * μ.real S := by
  rw [ratio_proj hs, ratio_eq]
  ring

/-- Free barycentric coordinates on the face where coordinate σ 0 vanishes. -/
def coords (σ : Equiv.Perm (Fin 4)) (y : Boundary) : Plane := ![y (σ 1), y (σ 2)]

theorem measure_coords (σ : Equiv.Perm (Fin 4)) {S : Set Boundary}
    (hs : S ⊆ SimplexBoundary.facet (σ 0)) :
    volume.real (coords σ '' S) = 2 * μ.real S := by
  let F := fun y : Boundary => σ⁻¹ • y
  have h : F '' S ⊆ SimplexBoundary.facet 0 := by
    rintro _ ⟨y,hy,rfl⟩
    simpa [F, SimplexBoundary.mem_facet] using hs hy
  have he : F '' S = (fun y => σ • y) ⁻¹' S := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      simpa only [F, mem_preimage, smul_inv_smul] using hz
    · intro hy
      exact ⟨σ • y,hy,inv_smul_smul _ _⟩
  have ht := base_area h
  rw [image_image, show (fun y => proj (F y)) = coords σ by
    funext y; simp [coords, proj, F], Measure.real, Measure.real, he,
    measure_preimage_smul] at ht
  exact ht

/-- Positive barycentric coefficients, excluding all three edges. -/
def strictT : Set Plane := {u | 0 < u 0 ∧ 0 < u 1 ∧ u 0 + u 1 < 1}

theorem strictT_volume : volume.real strictT = 1/2 := by
  have hz (i : Fin 2) : volume {x : Plane | x i = 0} = 0 := by
    let f : Plane →ₗ[ℝ] ℝ := LinearMap.proj i
    have hn : f ≠ 0 := by
      intro he
      have h : f 1 = 1 := rfl
      rw [he] at h
      exact zero_ne_one h
    have h := flat_null f 0 hn
    rw [map_zero] at h
    exact h
  have h : volume strictT = volume T := by
    apply measure_eq_measure_of_null_sdiff (s := strictT) (t := T) (fun _ h => ⟨h.1.le,h.2.1.le,h.2.2.le⟩)
    refine measure_mono_null ?_ (measure_union_null (hz 0)
      (measure_union_null (hz 1) hypotenuse_null))
    rintro x ⟨⟨h0,h1,h2⟩,hnot⟩
    exact or_iff_not_imp_left.mpr fun hn0 => or_iff_not_imp_left.mpr fun hn1 =>
      Classical.byContradiction fun hn2 => hnot ⟨h0.lt_of_ne (Ne.symm hn0), h1.lt_of_ne (Ne.symm hn1),
        h2.lt_of_ne hn2⟩
  rw [Measure.real,h]
  exact triangle_volume

theorem open_strictT : IsOpen strictT :=
  ((isOpen_lt continuous_const (continuous_apply (0 : Fin 2))).inter
    ((isOpen_lt continuous_const (continuous_apply (1 : Fin 2))).inter
      (isOpen_lt ((continuous_apply (0 : Fin 2)).add (continuous_apply (1 : Fin 2)))
        continuous_const)))

theorem sigma_strictT : IsSigmaCompact strictT := by
  have := open_strictT.locallyCompactSpace
  rw [isSigmaCompact_iff_sigmaCompactSpace]
  infer_instance

def blend {ι : Type} (a b c : ι → ℝ) (u : Plane) : ι → ℝ :=
  fun i => (1-u 0-u 1)*a i + u 0*b i + u 1*c i

def det (a b c : Plane) : ℝ := (b 0 - a 0)*(c 1 - a 1) - (c 0 - a 0)*(b 1 - a 1)

theorem blend_volume (a b c : Plane) :
    volume.real (blend a b c '' strictT) = |det a b c| / 2 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![b 0 - a 0, c 0 - a 0; b 1 - a 1, c 1 - a 1]
  have hd : LinearMap.det (Matrix.toLin' A) = det a b c := by
    rw [LinearMap.det_toLin', Matrix.det_fin_two]
    rfl
  have h : blend a b c '' strictT =
      (fun x => a + x) '' ((Matrix.toLin' A) '' strictT) := by
    rw [image_image]
    apply image_congr
    intro u _
    funext i
    fin_cases i <;> norm_num [blend, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, A] <;> ring
  rw [Measure.real, h, shift_volume, volume.addHaar_image_linearMap, hd, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]
  change _ * volume.real strictT = _
  rw [strictT_volume]
  ring

/-- Open triangle with base endpoints a,b and apex c, represented directly in
the ambient barycentric coordinates. This works for degenerate data too. -/
def cone (a b c : Boundary) : Set Boundary :=
  (fun y : Boundary => (y : Ambient)) ⁻¹' (blend a b c '' strictT)

theorem cone_measurable (a b c : Boundary) : MeasurableSet (cone a b c) := by
  have hf : Continuous (blend a b c) := by
    apply continuous_pi
    intro i
    unfold blend
    fun_prop
  apply MeasurableSet.preimage _ SimplexBoundary.continuous_coe.measurable
  obtain ⟨K,hK,h⟩ := sigma_strictT.image hf
  rw [← h]
  exact MeasurableSet.iUnion fun i => (hK i).measurableSet

variable {a b c : Boundary} {i : Fin 4}

theorem cone_subset (ha : a i = 0) (hb : b i = 0) (hc : c i = 0) :
    cone a b c ⊆ SimplexBoundary.facet i := by
  rintro x ⟨u,_,hu⟩
  change x i = 0
  simpa only [blend, ha, hb, hc, mul_zero, add_zero] using (congrFun hu i).symm

theorem blend_valid (ha : a i = 0) (hb : b i = 0) (hc : c i = 0)
    {u : Plane} (hu : u ∈ strictT) : blend a b c u ∈ simplexBoundary (Fin 4) := by
  obtain ⟨h0,h1,hs⟩ := hu
  have hp : 0 < 1-u 0-u 1 := by linarith
  refine ⟨⟨fun j => ?_, ?_⟩, ⟨i, by simp [blend,ha,hb,hc]⟩⟩
  · exact add_nonneg (add_nonneg (mul_nonneg hp.le (a.nonneg j))
      (mul_nonneg h0.le (b.nonneg j))) (mul_nonneg h1.le (c.nonneg j))
  · simp only [blend, Finset.sum_add_distrib, ← Finset.mul_sum, a.sum_eq_one,
      b.sum_eq_one, c.sum_eq_one]
    ring

theorem image_cone (σ : Equiv.Perm (Fin 4))
    (ha : a (σ 0) = 0) (hb : b (σ 0) = 0) (hc : c (σ 0) = 0) :
    coords σ '' cone a b c = blend (coords σ a) (coords σ b) (coords σ c) '' strictT := by
  ext z
  constructor
  · rintro ⟨x,⟨u,hu,hx⟩,rfl⟩
    refine ⟨u,hu,?_⟩
    funext j
    fin_cases j
    · exact congrFun hx (σ 1)
    · exact congrFun hx (σ 2)
  · rintro ⟨u,hu,rfl⟩
    refine ⟨SimplexBoundary.mk _ (blend_valid ha hb hc hu), ⟨u,hu,rfl⟩,?_⟩
    funext j
    fin_cases j <;> rfl

theorem cone_area (σ : Equiv.Perm (Fin 4))
    (ha : a (σ 0) = 0) (hb : b (σ 0) = 0) (hc : c (σ 0) = 0) :
    μ.real (cone a b c) = |det (coords σ a) (coords σ b) (coords σ c)| / 4 := by
  have h := measure_coords σ (cone_subset ha hb hc)
  rw [image_cone σ ha hb hc, blend_volume] at h
  linarith only [h]

/-- Every point of the triangle is strictly between the apex and an
interior point of the base, even when the triangle degenerates. -/
theorem cone_line {x : Boundary} (ha : a i = 0) (hb : b i = 0) (hx : x ∈ cone a b c) :
    ∃ t s : ℝ, ∃ z : Boundary, 0 < t ∧ t < 1 ∧ 0 < s ∧ s < 1 ∧
      (∀ j, z j = (1-s)*a j+s*b j) ∧ ∀ j, x j = (1-t)*z j+t*c j := by
  obtain ⟨u,⟨hu,hv,hs⟩,he⟩ := hx
  let s := u 0/(1-u 1)
  have hden : 0 < 1-u 1 := by linarith
  have hs0 : 0 < s := div_pos hu hden
  have hs1 : s < 1 := (div_lt_one hden).mpr (by linarith)
  let f : Ambient := fun j => (1-s)*a j+s*b j
  have hf : f ∈ simplexBoundary (Fin 4) := by
    refine ⟨⟨fun j => add_nonneg (mul_nonneg (sub_nonneg.mpr hs1.le) (a.nonneg j))
      (mul_nonneg hs0.le (b.nonneg j)), ?_⟩, ⟨i, by simp [f,ha,hb]⟩⟩
    simp only [f, Finset.sum_add_distrib, ← Finset.mul_sum, a.sum_eq_one,b.sum_eq_one]
    ring
  refine ⟨u 1,s,SimplexBoundary.mk _ hf,hv,by linarith,hs0,hs1,fun _ => rfl,fun j => ?_⟩
  have h := congrFun he j
  change x j = (1-u 1)*f j+u 1*c j
  refine h.symm.trans ?_
  unfold blend f s
  field_simp
  ring

end K3.FacetArea

namespace K3.Cone.Facet

theorem cone_area (σ : Equiv.Perm (Fin 4)) {a b c : Boundary}
    (ha : a (σ 0) = 0) (hb : b (σ 0) = 0) (hc : c (σ 0) = 0) :
    4 * μ.real (FacetArea.cone a b c) = |signed σ a b c| := by
  have he : signed σ a b c =
      FacetArea.det (FacetArea.coords σ a) (FacetArea.coords σ b) (FacetArea.coords σ c) := by
    simp [signed, Energy.det, xy, FacetArea.det, FacetArea.coords]
    ring
  rw [FacetArea.cone_area σ ha hb hc, he]
  ring

def Triangle.ofCone (σ : Equiv.Perm (Fin 4)) {a b c : Boundary} {k : ℕ} {i j : Point k}
    {w : ℝ} (ha : a (σ 0) = 0) (hb : b (σ 0) = 0) (hc : c (σ 0) = 0)
    (hside : xy σ b - xy σ a = rot (grad σ i j) w) :
    Triangle i j w a c (FacetArea.cone a b c) where
  σ := σ
  z' := b
  baseOn := ha
  endOn := hb
  apexOn := hc
  side := hside
  mass := (cone_area σ ha hb hc).ge

end K3.Cone.Facet

namespace K3.Cone

variable {k : ℕ} {v : Point k → ℝ} {i j : Point k} {a b z : Boundary} {s : ℝ}

theorem wins_segment (ha : a ∈ cell v i) (hb : b ∈ cell v i)
    (h0 : 0 < s) (h1 : s < 1) (hz : ∀ m, z m = (1-s)*a m+s*b m)
    (p : Point k) : z ∈ cell v p ↔ a ∈ cell v p ∧ b ∈ cell v p := by
  let L (x : Boundary) (q : Point k) := pairing (coord q) x + v q
  have hL (x : Boundary) (q : Point k) : x ∈ cell v q ↔ ∀ r, L x q ≤ L x r := by
    simp only [L,pairing_coord]
    rfl
  have hA (q : Point k) : L z q = (1-s)*L a q+s*L b q := by
    have h := affine_q v hz (coord q)
    unfold Cone.q at h
    unfold L
    linarith only [h]
  rw [hL] at ha hb
  rw [hL, hL, hL]
  have hp := sub_pos.mpr h1
  constructor
  · intro h
    specialize h i
    rw [hA,hA] at h
    constructor
    · intro r
      refine le_trans ?_ (ha r)
      exact le_of_mul_le_mul_left
        (by linarith only [h,mul_le_mul_of_nonneg_left (hb p) h0.le]) hp
    · intro r
      refine le_trans ?_ (hb r)
      exact le_of_mul_le_mul_left
        (by linarith only [h,mul_le_mul_of_nonneg_left (ha p) hp.le]) h0
  · rintro ⟨h,h'⟩ r
    rw [hA,hA]
    exact add_le_add (mul_le_mul_of_nonneg_left (h r) hp.le)
      (mul_le_mul_of_nonneg_left (h' r) h0.le)

theorem zero_segment (h0 : 0 < s) (h1 : s < 1)
    (hz : ∀ m, z m = (1-s)*a m+s*b m) (m : Fin 4) :
    z m = 0 ↔ a m = 0 ∧ b m = 0 := by
  rw [hz,add_eq_zero_iff_of_nonneg (mul_nonneg (sub_nonneg.mpr h1.le) (a.nonneg m))
    (mul_nonneg h0.le (b.nonneg m))]
  simp only [mul_eq_zero, (sub_pos.mpr h1).ne', h0.ne', false_or]

open Facet

/-- A shared side of two cells yields an admissible wedge for every apex.
The endpoint tests allow extra ties and zeroes at either endpoint, provided
that they do not persist along the shared side. -/
def Wedge.ofSegment (σ : Equiv.Perm (Fin 4)) {y : Boundary} {w : ℝ}
    (ha : a (σ 0) = 0) (hb : b (σ 0) = 0) (hy : y (σ 0) = 0)
    (hside : xy σ b - xy σ a = rot (grad σ i j) w)
    (hwin : ∀ p, a ∈ cell v p ∧ b ∈ cell v p ↔ p = i ∨ p = j)
    (hopen : ∀ m, a m = 0 ∧ b m = 0 ↔ m = σ 0) :
    Wedge v i j w (σ 0) y := by
  classical
  obtain ⟨hai,hbi⟩ := (hwin i).mpr (Or.inl rfl)
  have H (x : Boundary) : ∃ t s : ℝ, ∃ z : Boundary,
      x ∈ FacetArea.cone a b y → 0 < t ∧ t < 1 ∧ 0 < s ∧ s < 1 ∧
      (∀ m, z m = (1-s)*a m+s*b m) ∧ ∀ m, x m = (1-t)*z m+t*y m := by
    by_cases hx : x ∈ FacetArea.cone a b y
    · obtain ⟨t,s,z,h⟩ := FacetArea.cone_line ha hb hx
      exact ⟨t,s,z,fun _ => h⟩
    · exact ⟨0,0,a,fun h => False.elim (hx h)⟩
  choose t s z H using H
  refine {
    base := a
    touch₁ := hai
    touch₂ := ((hwin j).mpr (Or.inr rfl)).1
    region := FacetArea.cone a b y
    measurable := FacetArea.cone_measurable a b y
    triangle := Triangle.ofCone σ ha hb hy hside
    t := t
    z := z
    inside := fun x h => ⟨(H x h).1,(H x h).2.1⟩
    line := fun x h => (H x h).2.2.2.2.2
    winners := ?_
    openSide := ?_ }
  · intro x hx p
    obtain ⟨_,_,h0,h1,hz,_⟩ := H x hx
    exact (wins_segment hai hbi h0 h1 hz p).trans (hwin p)
  · intro x hx m
    obtain ⟨_,_,h0,h1,hz,_⟩ := H x hx
    exact (zero_segment h0 h1 hz m).trans (hopen m)


/-- Finite endpoint tests for all comparison edges. No choice of support
points, subdivisions, cones, or area estimates is needed in this data. -/
structure Sides (g : Energy.Graph) (label : Fin g.n ≃ Point k) (v : Point k → ℝ) where
  cells : ∀ i, (cell v i).Nonempty
  live : Fin g.m → Prop
  seam : ∀ e, ¬live e → g.jump (difference v label) e = 0
  face : Fin g.m → Fin 4
  src : ∀ e, live e → ∀ a, label (g.src e) a ≤ label (g.src e) (face e)
  dst : ∀ e, live e → ∀ a, label (g.dst e) a ≤ label (g.dst e) (face e)
  distinct : ∀ e, live e → g.src e ≠ g.dst e
  unique : ∀ e f, live e → live f → face e = face f →
    ((g.src f = g.src e ∧ g.dst f = g.dst e) ∨
     (g.src f = g.dst e ∧ g.dst f = g.src e)) → e = f
  side : ∀ e, live e → ∃ (σ : Equiv.Perm (Fin 4)) (a b : Boundary),
    σ 0 = face e ∧ a (σ 0) = 0 ∧ b (σ 0) = 0 ∧
    xy σ b - xy σ a = rot (grad σ (label (g.src e)) (label (g.dst e))) (g.w e) ∧
    (∀ p, a ∈ cell v p ∧ b ∈ cell v p ↔ p = label (g.src e) ∨ p = label (g.dst e)) ∧
    (∀ m, a m = 0 ∧ b m = 0 ↔ m = σ 0)

variable {g : Energy.Graph} {label : Fin g.n ≃ Point k}

def Sides.interfaces (H : Sides g label v) : Interfaces g label v where
  cells := H.cells
  live := H.live
  seam := H.seam
  face := H.face
  src := H.src
  dst := H.dst
  distinct := H.distinct
  unique := H.unique
  wedge e he y hy := by
    apply Classical.choice
    obtain ⟨σ,a,b,hσ,ha,hb,hside,hwin,hopen⟩ := H.side e he
    rw [← hσ] at hy ⊢
    exact ⟨Wedge.ofSegment σ ha hb hy hside hwin hopen⟩

theorem Sides.stable [NeZero k] (H : Sides g label v) (ht : NoTies v) :
    g.energy (difference v label) ≤
      2 * ∑ i, difference v label i * residual v (label i) :=
  H.interfaces.stable ht

end K3.Cone
