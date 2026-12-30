import K3.MeanControl

/-! A uniform estimate by integration along rays from a fixed point. The
first support is exact, so no gap is charged at the singular endpoint. -/
open Posture Posture.SimplexBoundary MeasureTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
namespace K3.Average

local instance rayCard : Fact (3 ≤ Fintype.card (Fin 4)) := ⟨by decide⟩
local instance rayCompact : CompactSpace F :=
  isCompact_iff_compactSpace.mp ((isClosed_eq (continuous_apply_coe (0 : Fin 4))
    (continuous_const (y := 0))).isCompact)

local instance rayFinite : IsFiniteMeasure ν :=
  ⟨by rw [ν_apply]; exact measure_lt_top _ _⟩

theorem ray_push (y : F) {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    ν.map (fun x => mix t x y) ≤ (ENNReal.ofReal ((1-t)^2)⁻¹) • ν := by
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
  apply (ENNReal.toReal_le_toReal (measure_ne_top ν _) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (measure_ne_top _ _))).mp
  have h := ENNReal.toReal_mono (measure_ne_top ν _) hμ
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_rpow, coe_nnnorm,
    Real.norm_of_nonneg hp.le] at h
  norm_num [Real.rpow_two] at h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), le_inv_mul_iff₀ (by positivity : 0 < (1-t)^2)]
  exact h

theorem ray_integral (y : F) {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1)
    {g : Boundary → ℝ} (hg : Continuous g) (hn : ∀ z, 0 ≤ g z) :
    (∫ x, g (mix t x y).val ∂ν) ≤ ((1-t)^2)⁻¹ * ∫ z, g z ∂μ := by
  have hc : Continuous (fun x => mix t x y) := (mix_cont t).comp (continuous_id.prodMk continuous_const)
  have hc' : Continuous (fun z : F => g z.val) := hg.comp continuous_subtype_val
  have : IsFiniteMeasure ((ENNReal.ofReal ((1-t)^2)⁻¹) • ν) := ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have aux := integral_mono_measure (ray_push y ht)
    (f := fun z : F => g z.val) (.of_forall fun z => hn _) (ci hc')
  rw [integral_map hc.measurable.aemeasurable hc'.aestronglyMeasurable,
    integral_smul_measure, smul_eq_mul] at aux
  rw [ENNReal.toReal_ofReal (by positivity)] at aux
  refine aux.trans (mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ ((1-t)^2)⁻¹))
  unfold ν
  rw [integral_subtype_comap (measurableSet_facet _) g]
  exact setIntegral_le_integral (ci hg) (.of_forall hn)

theorem ray_step {N j : ℕ} (hN : 0 < N) (hj : j < N)
    (x : F) {g : Boundary → ℝ} (hg : Continuous g) (hn : ∀ z, 0 ≤ g z) :
    (∫ y : F, g (path N (j+1) (x,y)) ∂ν) ≤
      (1/((j:ℝ)+1)^2) * ((N:ℝ)^2 * ∫ z, g z ∂μ) := by
  have h0 : 0 < step N (j+1) := by unfold step; positivity
  have hs := step_mem hN (show j+1 ≤ N from hj)
  have ht : 1 - step N (j+1) ∈ Ico (0:ℝ) 1 := ⟨sub_nonneg.mpr hs.2, by linarith⟩
  have eq (y : F) : path N (j+1) (x,y) = (mix (1-step N (j+1)) y x).val := by
    apply isometry_coe.injective
    dsimp only [path]
    rw [mix_eq hs, mix_eq (show 1-step N (j+1) ∈ Icc (0:ℝ) 1 from ⟨ht.1,ht.2.le⟩),
      sub_sub_cancel, add_comm]
  simp_rw [eq]
  refine (ray_integral x ht hg hn).trans_eq ?_
  rw [sub_sub_cancel, step, Nat.cast_add, Nat.cast_one]
  field_simp

theorem sum_invsq (N : ℕ) :
    ∑ j ∈ Finset.range N, 1 / ((j:ℝ)+1)^2 ≤ 2 - 2 / ((N:ℝ)+1) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    refine (add_le_add ih le_rfl).trans ?_
    field_simp
    nlinarith [Nat.cast_nonneg (α := ℝ) N]

def rayBill (N : ℕ) (g : Boundary → ℝ) (x y : F) :=
  8 / (N:ℝ) + 2 * ∑ j ∈ Finset.range N, g (path N (j+1) (x,y))

open Convergence
theorem ray_segment {N : ℕ} (hN : 0 < N) (x y : F)
    {k m : ℕ} [NeZero k] [NeZero m] {g : Boundary → ℝ} (hn : ∀ z, 0 ≤ g z)
    (hs : Common (U k) (U m) g) :
    (U k y.val - U m y.val) - (U k x.val - U m x.val) ≤ rayBill N g x y := by
  unfold Common at hs
  choose a hu hw hx using hs
  let p := (x,y)
  let v := fun j => path N j p
  let b := fun X => (pairing X y.val - pairing X x.val) / N
  let f := fun j => U k (v j) - U m (v j) +
    (if j = 0 then 4 / (N:ℝ) else b (a (v j)) + g (v j))
  have inc (j : ℕ) (hj : j < N) : f (j+1) - f j ≤ 2 * g (v (j+1)) := by
    have step' (X : Ambient) : b X = pairing X (v (j+1)) - pairing X (v j) :=
      (path_step hN hj p X).symm
    simp only [f, Nat.succ_ne_zero, ↓reduceIte]
    rw [step']
    split
    · obtain ⟨i,hi⟩ := U_attain k (v j)
      have hi' : b (coord i) ≤ 4 / (N:ℝ) := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        linarith only [(abs_le.mp (pairing_bound i x.val)).1,(abs_le.mp (pairing_bound i y.val)).2]
      rw [step'] at hi'
      linarith only [hi', hi, U_le i (v (j+1)), hw (v (j+1)) (v j)]
    · rw [step']
      linarith only [hu (v j) (v (j+1)), hw (v (j+1)) (v j)]
  have total := Finset.sum_le_sum (s := Finset.range N)
    (fun j hj => inc j (Finset.mem_range.mp hj))
  rw [Finset.sum_range_sub, ← Finset.mul_sum] at total
  have lo : -(4 / (N:ℝ)) ≤ b (a y.val) := by
    rw [← neg_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    linarith only [(abs_le.mp (hx y.val x.val)).2, (abs_le.mp (hx y.val y.val)).1]
  simp only [f, v, (path_ends hN p).1, (path_ends hN p).2, hN.ne', ↓reduceIte] at total
  change U k y.val - U m y.val - (U k x.val - U m x.val) ≤
    8 / (N:ℝ) + 2 * ∑ j ∈ Finset.range N, g (path N (j+1) p)
  dsimp only [p] at *
  rw [show 8 / (N:ℝ) = 4 / (N:ℝ) + 4 / (N:ℝ) by ring]
  linarith only [total, lo, hn y.val]

theorem ray_gap (k m : ℕ) [NeZero k] [NeZero m] :
    Common (U k) (U m) (gap k m) := by
  intro y
  obtain ⟨α, he⟩ := gap_attain k m y
  unfold loss at he
  refine ⟨coord α, fun z => ?_, fun z => ?_, pairing_bound α⟩
  · linarith only [he, Convergence.feasible m (coord α) y, U_le α z]
  · linarith only [he, U_le α y, Convergence.feasible m (coord α) z]

theorem ray_int {N : ℕ} (hN : 0 < N) (x : F)
    (k m : ℕ) [NeZero k] [NeZero m] :
    |(U k - U m) x.val - avg (U k - U m)| ≤
      8 / (N:ℝ) + 16 * (N:ℝ)^2 * ∫ z, gap k m z ∂μ := by
  let g := gap k m
  have hg : Continuous g := gap_cont k m
  have hn : ∀ z, 0 ≤ g z := gap_nonneg k m
  have hs : Common (U k) (U m) g := ray_gap k m
  have hs' : Common (U m) (U k) g := fun y => (hs y).imp fun _ h => ⟨h.2.1,h.1,h.2.2⟩
  let D := U k - U m
  have hc : Continuous D := (U_lipschitz k).continuous.sub (U_lipschitz m).continuous
  have he (y : F) : |D x.val - D y.val| ≤ rayBill N g x y := by
    simp only [D, Pi.sub_apply, abs_sub_le_iff]
    exact ⟨by linarith only [ray_segment hN x y hn hs'], ray_segment hN x y hn hs⟩
  have hi (j : ℕ) (_ : j ∈ Finset.range N) :
      Integrable (fun y : F => g (path N (j+1) (x,y))) ν :=
    ci (hg.comp ((path_cont _ _).comp (continuous_const.prodMk continuous_id)))
  have hsum := integrable_finsetSum _ hi
  have hi' : Integrable (rayBill N g x) ν := (integrable_const _).add (hsum.const_mul _)
  have h := norm_integral_le_integral_norm (μ := ν) (fun y : F => D x.val - D y.val)
  rw [integral_sub (integrable_const _) (ci (f := fun z : F => D z.val)
    (hc.comp continuous_subtype_val)), integral_const, smul_eq_mul, mass] at h
  simp only [Real.norm_eq_abs] at h
  have h' := h.trans (integral_mono_of_nonneg (.of_forall (fun _ => abs_nonneg _)) hi'
    (.of_forall he))
  unfold rayBill at h'
  rw [integral_add (integrable_const _) (hsum.const_mul _), integral_const, smul_eq_mul, mass,
    integral_const_mul, integral_finsetSum _ hi] at h'
  have h₁ := Finset.sum_le_sum (s := Finset.range N)
    (fun j hj => ray_step hN (Finset.mem_range.mp hj) x hg hn)
  rw [← Finset.sum_mul] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right
    ((sum_invsq N).trans (sub_le_self _ (by positivity)))
    (mul_nonneg (sq_nonneg _) (integral_nonneg hn)))
  change |D x.val - avg D| ≤ 8 / (N:ℝ) + 16 * (N:ℝ)^2 * ∫ z, g z ∂μ
  unfold avg
  rw [abs_le]
  constructor <;> linarith only [h₂, (abs_le.mp h').1, (abs_le.mp h').2]

theorem ray_uniform {N : ℕ} (hN : 0 < N) (x : Boundary)
    (k m : ℕ) [NeZero k] [NeZero m] :
    |(U k - U m) x - avg (U k - U m)| ≤
      8 / (N:ℝ) + 16 * (N:ℝ)^2 * ∫ z, gap k m z ∂μ := by
  obtain ⟨i,hi⟩ := x.exists_eq_zero
  let σ := Equiv.swap (0 : Fin 4) i
  have hx : σ • x ∈ facet (0:Fin 4) := by
    change (σ • x : Boundary) 0 = 0
    simpa [σ] using hi
  simpa only [Pi.sub_apply, U_smul] using ray_int hN ⟨σ • x,hx⟩ k m

theorem ray_bound {N : ℕ} (hN : 0 < N) (x : Ambient)
    (k m : ℕ) [NeZero k] [NeZero m] :
    |V k x - V m x| ≤ 16 / (N:ℝ) + 384 * (N:ℝ)^2 * (1/(k:ℝ) + 1/(m:ℝ)) := by
  apply V_cross_abs
  intro y z
  have h := mul_le_mul_of_nonneg_left (gap_integral_bound k m)
    (show 0 ≤ 32 * (N:ℝ)^2 by positivity)
  have hy := abs_le.mp (ray_uniform hN y k m)
  have hz := abs_le.mp (ray_uniform hN z k m)
  simp only [Pi.sub_apply] at hy hz
  rw [show 16 / (N:ℝ) = 8 / (N:ℝ) + 8 / (N:ℝ) by ring, abs_le]
  constructor <;> linarith only [h,hy.1,hy.2,hz.1,hz.2]

end K3.Average

namespace K3
open Convergence
theorem limit_ray_bound {N : ℕ} (hN : 0 < N) (x : Ambient) (k : ℕ) [NeZero k] :
    |V k x - limitPotential x| ≤ 16 / (N:ℝ) + 384 * (N:ℝ)^2 / k := by
  have h : Tendsto (fun m : ℕ => 1 / (m:ℝ)) atTop (nhds 0) := by
    simp only [one_div]
    exact tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have B := (tendsto_const_nhds (x := 16 / (N:ℝ))).add
    ((tendsto_const_nhds (x := 384 * (N:ℝ)^2)).mul
    ((tendsto_const_nhds (x := 1/(k:ℝ))).add h))
  rw [add_zero, mul_one_div] at B
  apply le_of_tendsto_of_tendsto (tendsto_const_nhds.sub (V_tendsto x)).abs B
  filter_upwards [eventually_gt_atTop 0] with m hm
  have : NeZero m := ⟨hm.ne'⟩
  exact Average.ray_bound hN x k m

theorem cube_bound (x : Ambient) (k : ℕ) (hk : 8000 ≤ k) :
    |V k x - limitPotential x| ≤ 100 / (k:ℝ)^((1:ℝ)/3) := by
  have : NeZero k := ⟨by omega⟩
  have hp : 0 < (k:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  let r := (k:ℝ)^((1:ℝ)/3)
  have hr : 0 < r := Real.rpow_pos_of_pos hp _
  have hr3 : r^3 = (k:ℝ) := by
    simpa only [r, one_div, Nat.cast_ofNat] using
      Real.rpow_inv_natCast_pow hp.le (show (3:ℕ) ≠ 0 by norm_num)
  have hr20 : 20 ≤ r := le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) hr.le
    ((show (20:ℝ)^3 ≤ k by norm_num; exact_mod_cast hk).trans_eq hr3.symm)
  let N := ⌈r/4⌉₊
  have hn : 0 < N := Nat.ceil_pos.mpr (by positivity)
  have hlo : r/4 ≤ (N:ℝ) := Nat.le_ceil _
  have hhi : (N:ℝ) < r/4+1 := Nat.ceil_lt_add_one (by positivity)
  have hb : (N:ℝ)^2 ≤ (3*r/10)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hr20,hhi]) _
  refine (limit_ray_bound hn x k).trans ?_
  have ha : 16 / (N:ℝ) ≤ 64 / r := by
    rw [div_le_div_iff₀ (by positivity) hr]
    linarith only [hlo]
  have hz : 384 * (N:ℝ)^2 / k ≤ 36 / r := by
    rw [← hr3]
    field_simp
    nlinarith only [hb, sq_nonneg r]
  exact (add_le_add ha hz).trans_eq (by rw [← add_div]; norm_num [r])

theorem weight_cube_bound (k : ℕ) (hk : 8000 ≤ k) (a : Point k) :
    |weight a - limitPotential (coord a)| ≤ 100 / (k:ℝ)^((1:ℝ)/3) := by
  have : NeZero k := ⟨by omega⟩
  rw [← V_grid a]
  exact cube_bound _ k hk

theorem midpoint_cube_bound (n : ℕ) (hn : 8000 ≤ degree n) :
    |atMid n - limitWeight| ≤ 100 / (scale n)^((1:ℝ)/3) := by
  rw [atMid_eq, identify]
  exact cube_bound _ _ hn

end K3
