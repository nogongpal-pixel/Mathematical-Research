import K3.Convergence

/-! A discrete segment estimate on a facet with nonuniform errors at the nodes. -/
open Posture Posture.SimplexBoundary MeasureTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
namespace K3.Average

local instance avgCard : Fact (3 ≤ Fintype.card (Fin 4)) := ⟨by decide⟩

abbrev F := ↥(facet (0 : Fin 4))

local instance avgCompact : CompactSpace F :=
  isCompact_iff_compactSpace.mp ((isClosed_eq (continuous_apply_coe (0 : Fin 4))
    (continuous_const (y := 0))).isCompact)

def ν : Measure F := μ.comap Subtype.val

theorem ν_apply (s : Set F) : ν s = μ (Subtype.val '' s) :=
  comap_subtype_coe_apply (measurableSet_facet _) _ _

local instance avgFinite : IsFiniteMeasure ν :=
  ⟨by rw [ν_apply]; exact measure_lt_top _ _⟩

theorem mass : ν.real univ = 1/4 := by
  rw [Measure.real, ν_apply, image_univ, Subtype.range_coe, uniformMeasure_facet]
  norm_num

def mix (t : ℝ) (x y : F) : F :=
  if h : t ∈ Icc (0:ℝ) 1 then
    let p := (1-t) • (x.val : Ambient) + t • (y.val : Ambient)
    have hp : p ∈ facetSet (0 : Fin 4) :=
      convex_facetSet _ ⟨x.val.mem.1, x.property⟩ ⟨y.val.mem.1, y.property⟩
        (sub_nonneg.mpr h.2) h.1 (sub_add_cancel 1 t)
    ⟨mk p ⟨hp.1, 0, hp.2⟩, hp.2⟩
  else x

theorem mix_eq {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (x y : F) :
    ((mix t x y).val : Ambient) = (1-t) • (x.val : Ambient) + t • (y.val : Ambient) := by
  simp [mix, ht]
  rfl

theorem mix_cont (t : ℝ) : Continuous (fun p : F × F => mix t p.1 p.2) := by
  by_cases ht : t ∈ Icc (0:ℝ) 1
  · apply continuous_induced_rng.mpr
    apply isometry_coe.isEmbedding.continuous_iff.mpr
    simp only [Function.comp_def, mix_eq ht]
    exact ((isometry_coe.continuous.comp (continuous_subtype_val.comp continuous_fst)).const_smul
      (1-t)).add ((isometry_coe.continuous.comp
        (continuous_subtype_val.comp continuous_snd)).const_smul t)
  · simpa only [mix, dite_eq_right ht] using (continuous_fst : Continuous (Prod.fst : F × F → F))

theorem push (y : F) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) :
    ν.map (fun x => mix t x y) ≤ (4:ℝ≥0∞) • ν := by
  have htc : t ∈ Icc (0:ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
  have hp : 0 < 1-t := by linarith [ht.2]
  have hc : Continuous (fun x => mix t x y) := (mix_cont t).comp (continuous_id.prodMk continuous_const)
  apply Measure.le_iff.mpr
  intro s hs
  let S := (fun x => mix t x y) ⁻¹' s
  have sub : AffineMap.homothety (y.val : Ambient) (1-t) ''
      ((fun x : Boundary => (x : Ambient)) '' (Subtype.val '' S)) ⊆
      (fun x : Boundary => (x : Ambient)) '' (Subtype.val '' s) := by
    rintro _ ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    refine ⟨_, ⟨mix t x y, hx, rfl⟩, ?_⟩
    dsimp only
    rw [mix_eq htc, AffineMap.homothety_apply]
    ext i
    simp only [vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have hd := facetDim_pos (ι := Fin 4)
  have hH := measure_mono (μ := μH[(Fintype.card (Fin 4) : ℝ) - 2]) sub
  rw [hausdorffMeasure_image_coe hd.le, hausdorffMeasure_homothety_image hd.le _ hp.ne',
    hausdorffMeasure_image_coe hd.le, ENNReal.smul_def, smul_eq_mul] at hH
  have hμ : ((‖1-t‖₊ ^ ((Fintype.card (Fin 4) : ℝ) - 2) : ℝ≥0) : ℝ≥0∞) * ν S ≤ ν s := by
    simp only [ν_apply, μ, uniformMeasure, Measure.smul_apply, smul_eq_mul]
    rw [mul_left_comm]
    exact mul_le_mul_right hH _
  rw [Measure.map_apply hc.measurable hs, Measure.smul_apply, smul_eq_mul]
  apply (ENNReal.toReal_le_toReal (measure_ne_top ν _) (ENNReal.mul_ne_top (by norm_num)
    (measure_ne_top _ _))).mp
  have h := ENNReal.toReal_mono (measure_ne_top ν _) hμ
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_rpow, coe_nnnorm,
    Real.norm_of_nonneg hp.le] at h
  norm_num [Real.rpow_two] at h
  rw [ENNReal.toReal_mul]
  norm_num
  change (ν S).toReal ≤ _
  nlinarith only [h, mul_le_mul_of_nonneg_right
    (show (1:ℝ)/4 ≤ (1-t)^2 by nlinarith only [ht.2]) (ENNReal.toReal_nonneg (a := ν S))]

theorem ci {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {ρ : Measure X} [IsFiniteMeasure ρ] {f : X → ℝ} (hc : Continuous f) :
    Integrable f ρ :=
  hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem integral_push (y : F) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2))
    {g : Boundary → ℝ} (hg : Continuous g) (hn : ∀ z, 0 ≤ g z) :
    (∫ x, g (mix t x y).val ∂ν) ≤ 4 * ∫ z, g z ∂μ := by
  have hc : Continuous (fun x => mix t x y) := (mix_cont t).comp (continuous_id.prodMk continuous_const)
  have hc' : Continuous (fun z : F => g z.val) := hg.comp continuous_subtype_val
  have : IsFiniteMeasure ((4:ℝ≥0∞) • ν) := ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top (by norm_num) (measure_lt_top _ _)⟩
  have aux := integral_mono_measure (push y ht)
    (f := fun z : F => g z.val) (.of_forall fun z => hn _) (ci hc')
  rw [integral_map hc.measurable.aemeasurable hc'.aestronglyMeasurable,
    integral_smul_measure, smul_eq_mul] at aux
  norm_num at aux
  refine aux.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 4))
  unfold ν
  rw [integral_subtype_comap (measurableSet_facet _) g]
  exact setIntegral_le_integral (ci hg) (.of_forall hn)

theorem four {f : Boundary → ℝ} (hc : Continuous f)
    (hs : ∀ (σ : Equiv.Perm (Fin 4)) y, f (σ • y) = f y) :
    (∫ x, f x ∂μ) = 4 * ∫ x : F, f x.val ∂ν := by
  have eq (i : Fin 4) : (∫ x in facet i, f x ∂μ) = ∫ x : F, f x.val ∂ν := by
    unfold ν
    rw [integral_subtype_comap (measurableSet_facet _) f]
    let σ := Equiv.swap (0:Fin 4) i
    have b := (measurePreserving_smul σ μ).setIntegral_preimage_emb
      (isometry_perm_smul σ).isClosedEmbedding.measurableEmbedding f (facet (σ 0))
    rw [preimage_smul_facet, show σ 0 = i by simp [σ]] at b
    simpa only [hs] using b.symm
  have h := integral_iUnion_ae (μ := μ) (s := facet) (f := f)
    (fun i => (measurableSet_facet i).nullMeasurableSet) (fun _ _ h => measure_facet_inter_facet h)
    (ci hc).integrableOn
  simp only [iUnion_facet, setIntegral_univ, tsum_fintype, eq, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h
  exact h

def avg (f : Boundary → ℝ) := 4 * ∫ x : F, f x.val ∂ν

theorem fluctuation {f : Boundary → ℝ} (hc : Continuous f)
    (hs : ∀ (σ : Equiv.Perm (Fin 4)) y, f (σ • y) = f y) :
    (∫ x, |f x - avg f| ∂μ) ≤ 16 * ∫ p : F × F, |f p.1.val - f p.2.val| ∂ν.prod ν := by
  have hi : Integrable (fun p : F × F => |f p.1.val - f p.2.val|) (ν.prod ν) :=
    ci ((hc.comp (continuous_subtype_val.comp continuous_fst)).sub
      (hc.comp (continuous_subtype_val.comp continuous_snd))).abs
  rw [four (f := fun x => |f x - avg f|) (hc.sub continuous_const).abs (fun σ y => by simp [hs]), integral_prod _ hi]
  have he (x : F) : |f x.val - avg f| ≤ 4 * ∫ y : F, |f x.val - f y.val| ∂ν := by
    have h := norm_integral_le_integral_norm (μ := ν) (fun y : F => f x.val - f y.val)
    rw [integral_sub (integrable_const _) (ci (f := fun z : F => f z.val) (hc.comp continuous_subtype_val)), integral_const,
      smul_eq_mul, mass] at h
    simp only [Real.norm_eq_abs] at h
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 4 by norm_num))
    rw [← abs_of_nonneg (show (0:ℝ) ≤ 4 by norm_num), ← abs_mul]
    exact congrArg abs (by unfold avg; ring)
  have h := integral_mono (ci ((hc.comp continuous_subtype_val).sub continuous_const).abs)
    (hi.integral_prod_left.const_mul 4) he
  rw [integral_const_mul] at h
  simp only [Function.comp_apply, Pi.sub_apply] at h
  linarith only [h]

theorem prod_push {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2))
    {g : Boundary → ℝ} (hg : Continuous g) (hn : ∀ z, 0 ≤ g z) :
    (∫ p : F × F, g (mix t p.1 p.2).val ∂ν.prod ν) ≤ ∫ z, g z ∂μ := by
  have hi : Integrable (fun p : F × F => g (mix t p.1 p.2).val) (ν.prod ν) :=
    ci (hg.comp (continuous_subtype_val.comp (mix_cont t)))
  rw [integral_prod_symm _ hi]
  refine (integral_mono hi.integral_prod_right (integrable_const _)
    (fun y => integral_push y ht hg hn)).trans_eq ?_
  rw [integral_const, smul_eq_mul, mass]
  ring

theorem prod_all {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    {g : Boundary → ℝ} (hg : Continuous g) (hn : ∀ z, 0 ≤ g z) :
    (∫ p : F × F, g (mix t p.1 p.2).val ∂ν.prod ν) ≤ ∫ z, g z ∂μ := by
  rcases le_total t (1/2) with h|h
  · exact prod_push ⟨ht.1,h⟩ hg hn
  have hv : 1-t ∈ Icc (0:ℝ) (1/2) := ⟨sub_nonneg.mpr ht.2, by linarith⟩
  have eq (x y : F) : mix t x y = mix (1-t) y x := by
    apply Subtype.ext
    apply isometry_coe.injective
    dsimp only
    rw [mix_eq ht, mix_eq (show 1-t ∈ Icc (0:ℝ) 1 from ⟨hv.1, by linarith only [hv.2]⟩),
      sub_sub_cancel, add_comm]
  have hi (s : ℝ) : Integrable (fun p : F × F => g (mix s p.1 p.2).val) (ν.prod ν) :=
    ci (hg.comp (continuous_subtype_val.comp (mix_cont s)))
  refine le_trans (le_of_eq ?_) (prod_push hv hg hn)
  rw [integral_prod _ (hi t), integral_prod_symm _ (hi (1-t))]
  simp only [eq]

def step (N j : ℕ) : ℝ := (j:ℝ)/N

theorem step_mem {N j : ℕ} (hN : 0 < N) (hj : j ≤ N) : step N j ∈ Icc (0:ℝ) 1 :=
  ⟨by unfold step; positivity, (div_le_one (by positivity : 0 < (N:ℝ))).mpr (Nat.cast_le.mpr hj)⟩

def path (N j : ℕ) (p : F × F) : Boundary := (mix (step N j) p.1 p.2).val

theorem path_cont (N j : ℕ) : Continuous (path N j) :=
  continuous_subtype_val.comp (mix_cont _)

theorem path_ends {N : ℕ} (hN : 0 < N) (p : F × F) :
    path N 0 p = p.1.val ∧ path N N p = p.2.val := by
  constructor <;> apply isometry_coe.injective <;> dsimp only [path]
  · rw [mix_eq (step_mem hN (Nat.zero_le _))]
    simp [step]
  · rw [mix_eq (step_mem hN (le_refl _))]
    simp [step, div_self (by positivity : (N:ℝ) ≠ 0)]

theorem path_pair {N j : ℕ} (hN : 0 < N) (hj : j ≤ N) (p : F × F) (x : Ambient) :
    pairing x (path N j p) =
      (1-step N j) * pairing x p.1.val + step N j * pairing x p.2.val := by
  have eq (l : Fin 4) : path N j p l =
      (1-step N j) * p.1.val l + step N j * p.2.val l :=
    congrFun (mix_eq (step_mem hN hj) p.1 p.2) l
  simp only [pairing, eq, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem path_step {N j : ℕ} (hN : 0 < N) (hj : j < N) (p : F × F) (x : Ambient) :
    pairing x (path N (j+1) p) - pairing x (path N j p) =
      (pairing x p.2.val - pairing x p.1.val) / N := by
  rw [path_pair hN hj p, path_pair hN hj.le p]
  unfold step
  rw [Nat.cast_succ]
  ring

def bill (N : ℕ) (g : Boundary → ℝ) (p : F × F) :=
  8 / (N:ℝ) + ∑ j ∈ Finset.range N, (g (path N j p) + g (path N (j+1) p))

def Common (u w g : Boundary → ℝ) := ∀ y : Boundary, ∃ x : Ambient,
      (∀ z, u z ≤ u y + (pairing x z - pairing x y) + g y) ∧
      (∀ z, w z ≤ w y + (pairing x z - pairing x y) + g y) ∧
      ∀ z, |pairing x z| ≤ 2

theorem segment {N : ℕ} (hN : 0 < N) (p : F × F) {u w g : Boundary → ℝ}
    (hs : Common u w g) :
    (u p.2.val - w p.2.val) - (u p.1.val - w p.1.val) ≤ bill N g p := by
  unfold Common at hs
  choose x hu hw hx using hs
  let m (y : Boundary) := (pairing (x y) p.2.val - pairing (x y) p.1.val) / N
  let v := fun j => path N j p
  let f := fun j => u (v j) - w (v j) + m (v j)
  have inc (j : ℕ) (hj : j < N) : f (j+1) - f j ≤ g (v j) + g (v (j+1)) := by
    dsimp only [f, m, v]
    rw [← path_step hN hj p, ← path_step hN hj p]
    linarith only [hu (v j) (v (j+1)), hw (v (j+1)) (v j)]
  have total := Finset.sum_le_sum (s := Finset.range N)
    (fun j hj => inc j (Finset.mem_range.mp hj))
  rw [Finset.sum_range_sub] at total
  simp only [f, v, (path_ends hN p).1, (path_ends hN p).2] at total
  have ends : m p.1.val - m p.2.val ≤ 8/(N:ℝ) := by
    unfold m
    rw [← sub_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    linarith only [(abs_le.mp (hx p.1.val p.1.val)).1, (abs_le.mp (hx p.1.val p.2.val)).2,
      (abs_le.mp (hx p.2.val p.1.val)).2, (abs_le.mp (hx p.2.val p.2.val)).1]
  unfold bill
  linarith only [total, ends]

theorem bill_integral {N : ℕ} (hN : 0 < N) {g : Boundary → ℝ}
    (hg : Continuous g) (hn : ∀ z, 0 ≤ g z) :
    (∫ p, bill N g p ∂ν.prod ν) ≤ (1/4)*(1/4)*(8 / (N:ℝ)) + 2*N*(∫ z, g z ∂μ) := by
  have hi (j : ℕ) : Integrable (fun p => g (path N j p)) (ν.prod ν) :=
    ci (hg.comp (path_cont _ _))
  let f (j : ℕ) := fun p => g (path N j p) + g (path N (j+1) p)
  have hi' (j : ℕ) (_ : j ∈ Finset.range N) : Integrable (f j) (ν.prod ν) :=
    (hi j).add (hi (j+1))
  unfold bill
  rw [integral_add (integrable_const _) (integrable_finsetSum _ hi'), integral_const, smul_eq_mul,
    Measure.real, ← Set.univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real, mass, integral_finsetSum _ hi']
  refine add_le_add le_rfl ?_
  have hb (j : ℕ) (hj : j ∈ Finset.range N) :
      (∫ p, f j p ∂ν.prod ν) ≤ (∫ z, g z ∂μ) + (∫ z, g z ∂μ) := by
    unfold f
    rw [integral_add (hi j) (hi (j+1))]
    have hj' := Finset.mem_range.mp hj
    exact add_le_add (prod_all (step_mem hN hj'.le) hg hn)
      (prod_all (step_mem hN hj') hg hn)
  exact (Finset.sum_le_sum hb).trans_eq (by simp; ring)

theorem mean_bound {N : ℕ} (hN : 0 < N) {u w g : Boundary → ℝ}
    (hu : Continuous u) (hw : Continuous w)
    (sym : ∀ (σ : Equiv.Perm (Fin 4)) y, (u - w) (σ • y) = (u - w) y)
    (hg : Continuous g) (hn : ∀ z, 0 ≤ g z) (hs : Common u w g) :
    (∫ x, |(u - w) x - avg (u - w)| ∂μ) ≤ 8 / (N:ℝ) + 32*N*(∫ z, g z ∂μ) := by
  have hs' : Common w u g := fun y => (hs y).imp fun _ h => ⟨h.2.1, h.1, h.2.2⟩
  have he (p : F × F) : |(u - w) p.1.val - (u - w) p.2.val| ≤ bill N g p := by
    simp only [Pi.sub_apply, abs_sub_le_iff]
    exact ⟨by linarith only [segment hN p hs'], segment hN p hs⟩
  have hi : Integrable (bill N g) (ν.prod ν) :=
    ci (continuous_const.add (continuous_finsetSum _ (fun j _ =>
      (hg.comp (path_cont N j)).add (hg.comp (path_cont N (j+1))))))
  have h := (integral_mono_of_nonneg (.of_forall fun p => abs_nonneg _)
    hi (.of_forall he)).trans (bill_integral hN hg hn)
  exact (fluctuation (hu.sub hw) sym).trans
    ((mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 16)).trans_eq (by ring))

end K3.Average
