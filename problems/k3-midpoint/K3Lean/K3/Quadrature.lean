import K3.FacetArea
import K3.Localization

/-! Equidistribution of the K3 boundary grid for continuous test functions. -/
open Posture MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace K3.Quadrature
open K3.Localization FacetArea

local instance quadCard : Fact (3 ≤ Fintype.card (Fin 4)) := ⟨by decide⟩

variable {m : ℕ}

def face (α : Point m) : Fin 4 := Classical.choose α.exists_eq_zero

theorem face_zero (α : Point m) : α (face α) = 0 :=
  Classical.choose_spec α.exists_eq_zero

def turn (α : Point m) : Equiv.Perm (Fin 4) := Equiv.swap 0 (face α)

@[simp] theorem turn_zero (α : Point m) : turn α 0 = face α := Equiv.swap_apply_left _ _

/-- Shifting all three face coordinates inward makes room for each box.
The retained sites still account asymptotically for all grid mass. -/
def inset (α : Point m) : Point (m+6) :=
  Site.mk (fun i => α i + if i = face α then 0 else 2) (mem_sites.mpr
    ⟨by
      rw [Finset.sum_add_distrib,α.sum_eq]
      congr 1
      generalize face α = a
      fin_cases a <;> decide,
     ⟨face α,by simp [face_zero]⟩⟩)

theorem inset_inj : Function.Injective (inset (m := m)) := by
  intro α β h
  apply Site.ext
  intro i
  have r (γ : Point m) : inset γ i - 2 = γ i := by
    by_cases hi : i = face γ
    · simp [inset,hi,face_zero]
    · simp [inset,hi]
  rw [← r α,h,r β]

def step (m : ℕ) : ℝ := 1/((m+6 : ℕ):ℝ)

theorem step_pos (m : ℕ) : 0 < step m := by unfold step; positivity

def base (α : Point m) := site (inset α)

@[simp] theorem base_zero (α : Point m) : base α (face α) = 0 := by
  simp [base,coord,inset,face_zero]

theorem base_pos (α : Point m) {i : Fin 4} (hi : i ≠ 0) :
    2 * step m ≤ base α (turn α i) := by
  have h : turn α i ≠ face α := by rw [← turn_zero α]; exact (turn α).injective.ne hi
  simp [base,coord,inset,h,step]
  rw [← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (by simp) (by positivity)

def box (α : Point m) : Set Boundary :=
  {y | y (face α) = 0 ∧
    y (turn α 1) ∈ Ioo (base α (turn α 1)) (base α (turn α 1) + step m) ∧
    y (turn α 2) ∈ Ioo (base α (turn α 2)) (base α (turn α 2) + step m)}

theorem measurable_box (α : Point m) : MeasurableSet (box α) :=
  (isClosed_eq (SimplexBoundary.continuous_apply_coe _) continuous_const).measurableSet.inter
    (((SimplexBoundary.continuous_apply_coe _).measurable measurableSet_Ioo).inter
      ((SimplexBoundary.continuous_apply_coe _).measurable measurableSet_Ioo))

theorem sum_turn (α : Point m) (y : Boundary) (h : y (face α) = 0) :
    y (turn α 1) + y (turn α 2) + y (turn α 3) = 1 := by
  have hp := (Equiv.sum_comp (turn α) (fun j => y j)).trans y.sum_eq_one
  simpa only [Fin.sum_univ_four,turn_zero,h,zero_add] using hp

theorem box_edge {α : Point m} {y : Boundary} (hy : y ∈ box α) :
    base α (turn α 3) - 2 * step m < y (turn α 3) ∧
    y (turn α 3) < base α (turn α 3) := by
  obtain ⟨h0,⟨h1,h2⟩,h3,h4⟩ := hy
  constructor <;> linarith only [sum_turn α y h0,sum_turn α _ (base_zero α),h1,h2,h3,h4]

theorem box_face {α : Point m} {y : Boundary} (hy : y ∈ box α) {i : Fin 4}
    (hi : y i = 0) : i = face α := by
  obtain ⟨j,rfl⟩ := (turn α).surjective i
  fin_cases j
  · exact turn_zero α
  · exact False.elim ((show 0 < y (turn α 1) from
      (base α).nonneg _ |>.trans_lt hy.2.1.1).ne' hi)
  · exact False.elim ((show 0 < y (turn α 2) from
      (base α).nonneg _ |>.trans_lt hy.2.2.1).ne' hi)
  · exact False.elim (((sub_nonneg.mpr (base_pos α (by decide : (3:Fin 4) ≠ 0))).trans_lt
      (box_edge hy).1).ne' hi)

theorem box_dist {α : Point m} {y : Boundary} (hy : y ∈ box α) :
    dist y (base α) ≤ 2 * step m := by
  rw [← SimplexBoundary.isometry_coe.dist_eq]
  have hs := step_pos m
  refine (dist_pi_le_iff (by positivity)).mpr (fun i => ?_)
  obtain ⟨j,rfl⟩ := (turn α).surjective i
  rw [Real.dist_eq,abs_le]
  fin_cases j
  · simp [turn_zero,hy.1,base_zero]; positivity
  · constructor <;> linarith! only [hy.2.1.1,hy.2.1.2,hs]
  · constructor <;> linarith! only [hy.2.2.1,hy.2.2.2,hs]
  · constructor <;> linarith! only [(box_edge hy).1,(box_edge hy).2]

theorem common_digit {i j : ℕ} {x : ℝ}
    (h : x ∈ Ioo ((i:ℝ)/(m+6:ℕ)) (i/(m+6:ℕ)+step m))
    (g : x ∈ Ioo ((j:ℝ)/(m+6:ℕ)) (j/(m+6:ℕ)+step m)) : i = j := by
  have hp : (0:ℝ) < (m+6:ℕ) := by positivity
  unfold step at h g
  rw [← add_div] at h g
  have h1 := (div_lt_div_iff_of_pos_right hp).mp (h.1.trans g.2)
  have h2 := (div_lt_div_iff_of_pos_right hp).mp (g.1.trans h.2)
  exact le_antisymm (Nat.lt_succ_iff.mp (by exact_mod_cast h1))
    (Nat.lt_succ_iff.mp (by exact_mod_cast h2))

theorem disjoint_box (m : ℕ) : Pairwise (Function.onFun Disjoint (box (m := m))) := by
  intro α β hn
  apply Set.disjoint_left.mpr
  intro y hy hz
  apply hn
  have hf : face β = face α := box_face hy hz.1
  have ht : turn β = turn α := by rw [turn,turn,hf]
  obtain ⟨_,hg,hh⟩ := hz
  rw [ht] at hg hh
  have h0 : inset α (turn α 0) = inset β (turn α 0) := by
    simp [turn_zero,inset,hf,face_zero,show β (face α) = 0 by rw [← hf,face_zero]]
  have h1 : inset α (turn α 1) = inset β (turn α 1) := common_digit hy.2.1 hg
  have h2 : inset α (turn α 2) = inset β (turn α 2) := common_digit hy.2.2 hh
  have he := (Equiv.sum_comp (turn α) (inset α)).trans
    ((inset α).sum_eq.trans ((inset β).sum_eq.symm.trans
      (Equiv.sum_comp (turn α) (inset β)).symm))
  rw [Fin.sum_univ_four,Fin.sum_univ_four,h0,h1,h2] at he
  apply inset_inj
  apply Site.ext
  intro i
  obtain ⟨j,rfl⟩ := (turn α).surjective i
  fin_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact Nat.add_left_cancel he

def low (α : Point m) := coords (turn α) (base α)

theorem image_box (α : Point m) :
    coords (turn α) '' box α =
      univ.pi (fun i => Ioo (low α i) (low α i + step m)) := by
  ext u
  constructor
  · rintro ⟨y,hy,rfl⟩ i _
    fin_cases i
    · exact hy.2.1
    · exact hy.2.2
  · intro h
    have h0 : u 0 ∈ Ioo (base α (turn α 1)) (base α (turn α 1)+step m) := h 0 trivial
    have h1 : u 1 ∈ Ioo (base α (turn α 2)) (base α (turn α 2)+step m) := h 1 trivial
    have hu : u ∈ T := by
      refine ⟨((base α).nonneg _).trans h0.1.le,((base α).nonneg _).trans h1.1.le,?_⟩
      linarith only [h0.2,h1.2,sum_turn α _ (base_zero α),base_pos α (by decide : (3:Fin 4) ≠ 0)]
    rw [← proj_facet] at hu
    obtain ⟨z,hz,rfl⟩ := hu
    refine ⟨turn α • z, ⟨?_,?_,?_⟩,?_⟩
    · rw [← turn_zero α,SimplexBoundary.smul_apply,show (turn α)⁻¹ (turn α 0) = 0 from (turn α).symm_apply_apply _]
      exact hz
    · rw [SimplexBoundary.smul_apply,show (turn α)⁻¹ (turn α 1) = 1 from (turn α).symm_apply_apply _]
      exact h0
    · rw [SimplexBoundary.smul_apply,show (turn α)⁻¹ (turn α 2) = 2 from (turn α).symm_apply_apply _]
      exact h1
    · simp [coords,proj]

theorem box_mass (α : Point m) :
    μ.real (box α) = 1/(2*((m+6:ℕ):ℝ)^2) := by
  have hs : box α ⊆ SimplexBoundary.facet (turn α 0) := by
    rw [turn_zero]
    exact fun _ h => h.1
  have h := measure_coords _ hs
  have hv : volume.real (coords (turn α) '' box α) = step m ^ 2 := by
    rw [image_box,Measure.real,Real.volume_pi_Ioo (a := low α)
      (b := fun i => low α i + step m)]
    simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal (step_pos m).le,pow_two]
  rw [hv,step,div_pow, one_pow] at h
  rw [mul_comm (2:ℝ), ← div_div]
  linarith only [h]

def cells (m : ℕ) : Set Boundary := ⋃ α : Point m, box α

theorem measurable_cells (m : ℕ) : MeasurableSet (cells m) := MeasurableSet.iUnion measurable_box

theorem cells_mass (m : ℕ) :
    μ.real (cells m) = (Fintype.card (Point m):ℝ) * (1/(2*((m+6:ℕ):ℝ)^2)) := by
  rw [cells,measureReal_iUnion_fintype (disjoint_box m) measurable_box]
  simp only [box_mass,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem count_control (m : ℕ) [NeZero m] {B ε : ℝ} (hB : 0 ≤ B) (he : 0 ≤ ε) :
    (Fintype.card (Point m):ℝ)*ε +
      2*((Fintype.card (Point (m+6)):ℝ) - Fintype.card (Point m))*B ≤
    (Fintype.card (Point (m+6)):ℝ) * (ε + 24*B/((m+6:ℕ):ℝ)) := by
  rw [card_points,card_points]
  push_cast
  rw [mul_add]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right _ he
    gcongr; linarith
  · rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    ring_nf
    nlinarith [Nat.cast_nonneg (α := ℝ) m, mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hB]

def mean (k : ℕ) (f : Boundary → ℝ) :=
  if h : k = 0 then 0 else
    letI : NeZero k := ⟨h⟩
    (∑ α : Point k, f (site α)) / (Fintype.card (Point k):ℝ)

theorem mean_eq {k : ℕ} [NeZero k] (f : Boundary → ℝ) :
    mean k f = (∑ α : Point k, f (site α)) / (Fintype.card (Point k):ℝ) := by
  simp [mean,NeZero.ne k]

theorem mean_neg {k : ℕ} [NeZero k] (f : Boundary → ℝ) :
    mean k (-f) = -mean k f := by
  simp [mean_eq,Finset.sum_neg_distrib,neg_div]

variable {f : Boundary → ℝ} {B ε : ℝ}

theorem sum_comparison (m : ℕ) (hf : ∀ y, |f y| ≤ B) :
    (∑ α : Point m, f (base α)) + (Fintype.card (Point m):ℝ)*B ≤
    (∑ β : Point (m+6), f (site β)) + (Fintype.card (Point (m+6)):ℝ)*B := by
  let e : Point m ↪ Point (m+6) := ⟨inset,inset_inj⟩
  let g (β : Point (m+6)) := f (site β) + B
  have hs : ∑ α, g (e α) ≤ ∑ β, g β := by
    rw [← Finset.sum_map]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun β _ _ => by unfold g; linarith only [(abs_le.mp (hf (site β))).1])
  simp only [g,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
  exact hs

theorem local_integral (hf : Integrable f μ)
    (hmod : ∀ x y, dist x y ≤ 2 * step m → f x - f y ≤ ε) (α : Point m) :
    2*((m+6:ℕ):ℝ)^2 * (∫ y in box α, f y ∂μ) ≤ f (base α) + ε := by
  have h := setIntegral_mono_on hf.integrableOn (integrable_const (f (base α)+ε)).integrableOn
    (measurable_box α) (fun y hy => sub_le_iff_le_add'.mp (hmod y _ (box_dist hy)))
  rw [setIntegral_const,smul_eq_mul,box_mass] at h
  rw [div_mul_eq_mul_div,one_mul] at h
  exact (le_div_iff₀' (by positivity)).mp h

theorem global_integral (hf : Integrable f μ) (hB : ∀ y, |f y| ≤ B)
    (hmod : ∀ x y, dist x y ≤ 2 * step m → f x - f y ≤ ε) :
    2*((m+6:ℕ):ℝ)^2 * (∫ y, f y ∂μ) ≤
    (∑ α : Point m, f (base α)) + (Fintype.card (Point m):ℝ)*ε +
      (2*((m+6:ℕ):ℝ)^2 - Fintype.card (Point m))*B := by
  rw [← integral_add_compl (measurable_cells m) hf,mul_add]
  apply add_le_add
  · rw [cells, integral_iUnion_fintype measurable_box (disjoint_box m)
      (fun _ => hf.integrableOn), Finset.mul_sum]
    simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) (fun α _ => local_integral hf hmod α))
  · have h := setIntegral_mono_on hf.integrableOn (integrable_const B).integrableOn
      (measurable_cells m).compl (fun y _ => (le_abs_self _).trans (hB y))
    rw [setIntegral_const,smul_eq_mul,measureReal_compl (measurable_cells m),probReal_univ,
      cells_mass] at h
    refine (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 2*((m+6:ℕ):ℝ)^2)).trans_eq ?_
    field_simp

theorem one_side [NeZero m] (hf : Integrable f μ) (hB : ∀ y, |f y| ≤ B)
    (he : 0 ≤ ε) (hmod : ∀ x y, dist x y ≤ 2 * step m → f x - f y ≤ ε) :
    (∫ y, f y ∂μ) - mean (m+6) f ≤ ε + 24*B / ((m+6:ℕ):ℝ) := by
  have hbi := integral_mono hf (integrable_const B)
    (fun y => (le_abs_self _).trans (hB y))
  rw [integral_const,smul_eq_mul,probReal_univ,one_mul] at hbi
  have hbp : 0 ≤ B := (abs_nonneg _).trans (hB opposite)
  have hc := count_control m hbp he
  have hi := global_integral hf hB hmod
  have hs := sum_comparison m hB
  have hcard : (Fintype.card (Point (m+6)) : ℝ) = 2*((m+6:ℕ):ℝ)^2 + 2 := by
    exact_mod_cast card_points (m+6)
  rw [mean_eq,sub_le_comm,le_div_iff₀ (by positivity)]
  rw [hcard] at hc hs ⊢
  linarith only [hi, hs, hc, hbi]

/-- The error against a continuous observable is bounded by its oscillation
at radius 2/k and the mass of the omitted grid layers. -/
theorem estimate [NeZero m] (hf : Integrable f μ) (hB : ∀ y, |f y| ≤ B)
    (he : 0 ≤ ε) (hmod : ∀ x y, dist x y ≤ 2 * step m → |f x - f y| ≤ ε) :
    |mean (m+6) f - (∫ y, f y ∂μ)| ≤ ε + 24*B / ((m+6:ℕ):ℝ) := by
  have hp := one_side hf hB he (fun x y h => (abs_le.mp (hmod x y h)).2)
  have hn := one_side hf.neg (fun y => by simpa using hB y) he
    (fun x y h => by simp only [Pi.neg_apply]; linarith only [(abs_le.mp (hmod x y h)).1])
  simp only [mean_neg,Pi.neg_apply,integral_neg] at hn
  rw [abs_le]
  constructor <;> linarith only [hp, hn]

theorem converges_boundary (f : Boundary → ℝ) (hc : Continuous f) :
    Tendsto (fun k => mean k f) atTop (𝓝 (∫ y, f y ∂μ)) := by
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hb (y : Boundary) : |f y| ≤ B := by simpa using hB y (mem_univ _)
  have hi : Integrable f μ := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply Metric.tendsto_nhds.mpr
  intro η hη
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hc) (η/2) (half_pos hη)
  have hcst (a : ℝ) : Tendsto (fun n : ℕ => a/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 6,(hcst 2).eventually (gt_mem_nhds hδ),
    (hcst (24*B)).eventually (gt_mem_nhds (half_pos hη))] with k hk hkδ hkη
  obtain ⟨m,rfl⟩ : ∃ m, k = m+6 := ⟨k-6,by omega⟩
  have : NeZero m := ⟨by omega⟩
  have hs : 2*step m < δ := by simpa only [step,mul_one_div] using hkδ
  rw [Real.dist_eq]
  apply lt_of_le_of_lt (estimate (m := m) hi hb (half_pos hη).le ?_)
  · change 24*B / ((m+6 : ℕ):ℝ) < η/2 at hkη
    linarith
  · intro x y h
    rw [← Real.dist_eq]
    exact (hd (h.trans_lt hs)).le

theorem converges (f : Ambient → ℝ) (hc : Continuous f) :
    Tendsto (fun k => gridMean k f) atTop (𝓝 (∫ y : Boundary, f y ∂μ)) := by
  apply (converges_boundary (fun y => f y) (hc.comp SimplexBoundary.continuous_coe)).congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  have : NeZero k := ⟨hk.ne'⟩
  rw [mean_eq]
  rfl

end K3.Quadrature
