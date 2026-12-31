module

public import MirrorPeriods.SunsetExtra.Twist

/-!
# Recovering the regular germ from its derivative on the sector
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open MeasureTheory Filter
open scoped Topology

open Metric
variable {c δ : ℝ} {a z : ℂ} {f g : ℂ → ℂ}

theorem wedge_star_at (hc : 0 < c) (ha : ‖a‖ + c*‖a-1‖ < 1) :
    StarConvex ℝ a (wedge c) := by
  have h : a ∈ wedge c := by
    change ‖a‖ < 1+c*‖a-1‖
    linarith only [ha,mul_nonneg hc.le (norm_nonneg (a-1))]
  apply (starConvex_iff_forall_pos h).mpr
  intro z hz x y hx hy hxy
  have h₁ := norm_add_le (x • a) (y • z)
  have h₂ := norm_sub_le (x • a + y • z - 1) (x • (a-1))
  have he : x • a + y • z - 1 - x • (a-1) = y • (z-1) := by
    rw [show x = 1-y by linarith]
    simp [Complex.real_smul]
    ring
  rw [he,norm_smul,norm_smul,Real.norm_of_nonneg hy.le,Real.norm_of_nonneg hx.le] at h₂
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hy.le,Real.norm_of_nonneg hx.le] at h₁
  change ‖z‖ < 1+c*‖z-1‖ at hz
  change ‖x • a + y • z‖ < 1+c*‖x • a + y • z - 1‖
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hc.le,hxy,
    mul_lt_mul_of_pos_left ha hx,mul_lt_mul_of_pos_left hz hy]

theorem wedge_star_near (hc : 0 < c) (hc' : c < 1) (hδ : 0 < δ) :
    ∃ a ∈ ball (1:ℂ) δ, StarConvex ℝ a (wedge c ∩ ball 1 δ) := by
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_min hδ (show (0:ℝ)<1 by norm_num))
  obtain ⟨hbδ,hb₁⟩ := lt_min_iff.mp hb'
  have ha : ((1-b:ℝ):ℂ) ∈ ball (1:ℂ) δ := by
    simpa [mem_ball,dist_eq_norm,abs_of_pos hb]
  refine ⟨_,ha,(wedge_star_at hc ?_).inter ((convex_ball _ _).starConvex ha)⟩
  rw [Complex.norm_of_nonneg (sub_nonneg.mpr hb₁.le)]
  rw [Complex.ofReal_sub,Complex.ofReal_one,sub_right_comm (1:ℂ),sub_self,zero_sub,
    norm_neg,Complex.norm_of_nonneg hb.le]
  nlinarith

theorem tip_primitive (hc : 0 < c) (hc' : c < 1)
    (hg : AnalyticAt ℂ g 1)
    (hf : ∀ᶠ z in 𝓝[wedge c] (1:ℂ), HasDerivAt f (g z) z) :
    ∃ P : ℂ → ℂ, AnalyticAt ℂ P 1 ∧ deriv P 1 = g 1 ∧
      f =ᶠ[𝓝[wedge c] (1:ℂ)] P := by
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp
    (hg.eventually_analyticAt.and (eventually_nhdsWithin_iff.mp hf))
  obtain ⟨a,ha,hs⟩ := wedge_star_near hc hc' hδ
  have hd : DifferentiableOn ℂ g (ball 1 δ) := fun z hz =>
    (h hz).1.differentiableAt.differentiableWithinAt
  obtain ⟨P,hP,hP'⟩ := hd.isExactOn_ball.with_val_at a (f a)
  have hPd : DifferentiableOn ℂ P (ball 1 δ) :=
    fun z hz => (hP' z hz).differentiableAt.differentiableWithinAt
  refine ⟨P,hPd.analyticAt (ball_mem_nhds _ hδ),(hP' _ (mem_ball_self hδ)).deriv,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (1:ℂ) hδ)]
    with z hz hz'
  have hm := hs.segment_subset (show z ∈ wedge c ∩ ball 1 δ from ⟨hz,hz'⟩)
  exact primitive_eq (convex_segment a z) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    hP.symm (fun _ ht => (h (hm ht).2).2 (hm ht).1) (fun _ ht => hP' _ (hm ht).2)

variable {n j : ℕ} {B : ℕ → ℕ → ℝ} {A : ℕ → ℂ → ℂ} {L : ℕ → ℝ}

theorem logTarget_deriv (hn : 4 ≤ n) (hz : z ∈ wedge (99/100))
    (hz' : z ∈ Complex.slitPlane) :
    HasDerivAt (logTarget n) (sourceB n z / z) z := by
  have hc := wedge_subset_cap le_rfl hz
  have h := (Complex.hasDerivAt_log hz').add (sourceLog_deriv hn z hc (wedge_ne hz))
  rw [sourceB_relation hn hc (wedge_ne hz),add_div,one_div,mul_div_cancel_left₀ _ (Complex.slitPlane_ne_zero hz')]
  exact h

theorem wedge_cluster (hc : 0 < c) : (𝓝[wedge c] (1:ℂ)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot]
  apply closure_mono (ball_subset_closedExceptOne.trans (closedExceptOne_subset hc))
  simp [closure_ball (0:ℂ) one_ne_zero]

def ambientRemainder (n : ℕ) (A : ℕ → ℂ → ℂ) (L : ℕ → ℝ) (j : ℕ) (z : ℂ) :=
  frobeniusAmbient A j z - (L j:ℂ) * sourceB n z

/-- The regular part of the ambient function evaluated at the endpoint. -/
def ambientValue (n : ℕ) (A : ℕ → ℂ → ℂ) (L : ℕ → ℝ) (j : ℕ) :=
  limUnder (𝓝[wedge (99/100)] (1:ℂ)) (ambientRemainder n A L j)

theorem AmbientLaw.regular_limit (h : AmbientLaw n B A L) (hj : j < n) :
    Tendsto (ambientRemainder n A L j) (𝓝[wedge (99/100)] 1)
      (𝓝 (ambientValue n A L j)) := by
  obtain ⟨f,hf,he⟩ := h.regular j hj
  have ht : Tendsto (ambientRemainder n A L j) (𝓝[wedge (99/100)] 1) (𝓝 (f 1)) :=
    (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' he
  have := wedge_cluster (show (0:ℝ) < 99/100 by norm_num)
  rwa [ambientValue,ht.limUnder_eq]

theorem AmbientLaw.ambientValue_zero (h : AmbientLaw n B A L) (hn : 4 ≤ n) :
    ambientValue n A L 0 = 0 := by
  have := wedge_cluster (show (0:ℝ) < 99/100 by norm_num)
  apply tendsto_nhds_unique (h.regular_limit (by omega : 0<n))
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [ambientRemainder,frobeniusAmbient,twist_zero_index,h.L0,h.primary z (wedge_sourceDomain hz),
    Complex.ofReal_one,one_mul,sub_self]

theorem AmbientLaw.regularLocal_exists (h : AmbientLaw n B A L) (hn : 4 ≤ n) (hj : j < n) :
    ∃ P : ℂ → ℂ, AnalyticAt ℂ P 1 ∧ deriv P 1 = ambientValue n A L j ∧
      ∀ᶠ z in 𝓝[wedge (99/100)] (1:ℂ),
        frobeniusLocal A (j+1) z = P z + (L j:ℂ) * logTarget n z := by
  obtain ⟨f,hf,he⟩ := h.regular j hj
  have h₁ : AnalyticAt ℂ (fun z => f z / z) 1 := hf.div analyticAt_id one_ne_zero
  have h₂ : ∀ᶠ z in 𝓝[wedge (99/100)] (1:ℂ), HasDerivAt
      (fun v => frobeniusLocal A (j+1) v - (L j:ℂ) * logTarget n v) (f z / z) z := by
    filter_upwards [self_mem_nhdsWithin,he,mem_nhdsWithin_of_mem_nhds
      (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)] with z hz he' hz'
    have hh : f z = ambientRemainder n A L j z := he'
    rw [hh,ambientRemainder,sub_div,mul_div_assoc]
    exact (h.frobenius_deriv hj (wedge_sourceDomain hz) hz').sub
      ((logTarget_deriv hn hz hz').const_mul _)
  obtain ⟨P,hP,hd,hp⟩ := tip_primitive (by norm_num) (by norm_num) h₁ h₂
  refine ⟨P,hP,?_,hp.mono fun _ h => sub_eq_iff_eq_add.mp h⟩
  have := wedge_cluster (show (0:ℝ) < 99/100 by norm_num)
  rw [hd,div_one]
  exact tendsto_nhds_unique (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((h.regular_limit hj).congr' (he.mono fun _ h => h.symm))

def localMode (L : ℕ → ℝ) (j : ℕ) : ℂ := if j = 0 then 0 else (L (j-1):ℂ)

def localSlope (n : ℕ) (A : ℕ → ℂ → ℂ) (L : ℕ → ℝ) (j : ℕ) :=
  if j = 0 then 0 else ambientValue n A L (j-1)

def AmbientLaw.regularLocal (h : AmbientLaw n B A L) (hn : 4 ≤ n) : ℕ → ℂ → ℂ
  | 0 => fun _ => 1
  | j+1 => if hj : j < n then (h.regularLocal_exists hn hj).choose else fun _ => 0

theorem AmbientLaw.regularLocal_spec (h : AmbientLaw n B A L) (hn : 4 ≤ n) (hj : j ≤ n) :
    AnalyticAt ℂ (h.regularLocal hn j) 1 ∧ deriv (h.regularLocal hn j) 1 = localSlope n A L j ∧
      ∀ᶠ z in 𝓝[wedge (99/100)] (1:ℂ),
        frobeniusLocal A j z = h.regularLocal hn j z + localMode L j * logTarget n z := by
  cases j with
  | zero =>
    simp [regularLocal,localMode,localSlope,frobeniusLocal,twist_zero_index,preLocal,analyticAt_const]
  | succ j =>
    simpa only [regularLocal,dite_eq_left (show j < n from hj),localMode,localSlope,
      Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel] using (h.regularLocal_exists hn hj).choose_spec

end MirrorPeriods.Sunset
