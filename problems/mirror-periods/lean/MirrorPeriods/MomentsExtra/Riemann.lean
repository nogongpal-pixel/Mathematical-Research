module

public import MirrorPeriods.MomentsExtra.AffineApprox
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Riemann approximation on bounded windows of the logarithmic coordinate
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Moments

open Finset PowerSeries Filter
open scoped Topology
open MeasureTheory PowerSeries.WithPiTopology


def width (a b : ℝ) (n : ℕ) := (b-a) / ((n:ℝ)+1)
def walk (a d : ℝ) (i : ℕ) := a + (i:ℝ) * d

variable {a b d : ℝ} {g : ℝ → ℝ}

theorem width_pos (hab : a < b) (n : ℕ) : 0 < width a b n :=
  div_pos (sub_pos.mpr hab) (by positivity)

theorem width_lim (a b : ℝ) : Tendsto (width a b) atTop (𝓝 0) := by
  exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1
    tendsto_natCast_atTop_atTop)

@[simp] theorem walk_start (a d : ℝ) : walk a d 0 = a := by simp [walk]

theorem walk_step (a d : ℝ) (i : ℕ) : walk a d (i+1) = walk a d i + d := by
  simp [walk, add_mul, add_assoc]

theorem walk_mono (a : ℝ) (hd : 0 < d) : StrictMono (walk a d) :=
  fun _ _ h => add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) hd) _

theorem walk_end (a b : ℝ) (n : ℕ) : walk a (width a b n) (n+1) = b := by
  rw [walk, width, Nat.cast_succ, mul_div_cancel₀ _ (by positivity), add_sub_cancel]

theorem riemann_walk (hab : a < b) (hg : Continuous g) :
    Tendsto (fun n => ∑ i ∈ range (n+1), width a b n * g (walk a (width a b n) i)) atTop
      (𝓝 (∫ x in a..b, g x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let r := ε / 2 / (b-a)
  have hp : 0 < r := div_pos (by positivity) (sub_pos.mpr hab)
  obtain ⟨δ, hδ, hw⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (hg.continuousOn (s := Set.Icc a b))) r hp
  filter_upwards [(width_lim a b).eventually (gt_mem_nhds hδ)] with n hn
  let t := walk a (width a b n)
  have hd := width_pos hab n
  have hmono := walk_mono a hd
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (a := t) (n := n+1) (fun i _ => hg.intervalIntegrable (t i) (t (i+1)) (μ := volume))
  rw [show t 0 = a from walk_start _ _, show t (n+1) = b from walk_end _ _ _] at hsum
  rw [dist_eq_norm, ← hsum, ← sum_sub_distrib]
  refine lt_of_le_of_lt ((norm_sum_le _ _).trans
    (sum_le_card_nsmul _ _ (r * width a b n) ?_)) ?_
  rotate_left
  · rw [card_range, nsmul_eq_mul, Nat.cast_succ, mul_left_comm, width,
      mul_div_cancel₀ _ (by positivity), div_mul_cancel₀ _ (sub_pos.mpr hab).ne']
    exact half_lt_self hε
  intro i hi
  have hstep : t (i+1) - t i = width a b n := by
    simp [t, walk_step]
  have hae : width a b n * g (walk a (width a b n) i) = ∫ _x in t i..t (i+1), g (t i) := by
    rw [intervalIntegral.integral_const, hstep, smul_eq_mul]
  rw [hae, ← intervalIntegral.integral_sub intervalIntegrable_const (hg.intervalIntegrable _ _),
    ← abs_of_pos hd, ← hstep]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
  rw [Set.uIoc_of_le (hmono.monotone (Nat.le_succ i))] at hx
  have h1 : a ≤ t i := (walk_start _ _).symm.trans_le (hmono.monotone (Nat.zero_le i))
  have h2 : x ≤ b := hx.2.trans ((hmono.monotone (Nat.succ_le_of_lt (mem_range.mp hi))).trans_eq
    (walk_end _ _ _))
  rw [← dist_eq_norm]
  refine (hw _ ⟨h1, hx.1.le.trans h2⟩ _ ⟨h1.trans hx.1.le, h2⟩ ?_).le
  rw [dist_comm, Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
  exact (sub_le_sub_right hx.2 _).trans_lt (hstep.trans_lt hn)

/-! Positive profiles on the logarithmic coordinate. -/

def logistic (x : ℝ) := 1 / (1 + Real.exp x)
def softplus (x : ℝ) := Real.log (1 + Real.exp x)

structure Profile (g : ℝ → ℝ) : Prop where
  pos : ∀ x, 0 < g x
  cont : Continuous g
  mono : Monotone g
  mid : ∀ x y, g x * g y ≤ (g ((x+y)/2))^2

@[fun_prop] theorem logistic_continuous : Continuous logistic := by
  unfold logistic
  exact continuous_const.div (continuous_const.add Real.continuous_exp) fun x => by positivity

@[fun_prop] theorem softplus_continuous : Continuous softplus :=
  (continuous_const.add Real.continuous_exp).log fun x => (show 0 < 1 + Real.exp x by positivity).ne'

theorem logistic_inside (x : ℝ) : Inside (logistic x) :=
  ⟨one_div_pos.mpr (by positivity), (div_lt_one (by positivity : 0 < 1 + Real.exp x)).mpr
    (lt_add_of_pos_right _ (Real.exp_pos x))⟩

theorem softplus_pos (x : ℝ) : 0 < softplus x :=
  Real.log_pos (lt_add_of_pos_right _ (Real.exp_pos x))

theorem softplus_step (hd : 0 < d) (x : ℝ) :
    softplus x ≤ softplus (x+d) ∧ softplus (x+d) - softplus x ≤ d := by
  constructor
  · exact Real.log_le_log (by positivity)
      (add_le_add_right (Real.exp_le_exp.mpr (le_add_of_nonneg_right hd.le)) _)
  rw [softplus, softplus, sub_le_iff_le_add, ← Real.exp_le_exp, Real.exp_log (by positivity),
    Real.exp_add, Real.exp_add, Real.exp_log (by positivity)]
  linarith only [Real.add_one_le_exp d, hd]

def gridWeight (g : ℝ → ℝ) (a d : ℝ) (i : ℕ) :=
  d * Real.exp (-walk a d i) * g (walk a d i)

theorem Profile.grid (hg : Profile g) (a : ℝ) (hd : 0 < d) : Ratios (gridWeight g a d) := by
  have hp (i : ℕ) : 0 < gridWeight g a d i :=
    mul_pos (mul_pos hd (Real.exp_pos _)) (hg.pos _)
  refine ⟨hp, antitone_nat_of_succ_le fun i => ?_⟩
  rw [ratio, ratio, div_le_div_iff₀ (hp (i+1)) (hp i)]
  have h := hg.mid (walk a d (i+1+1)) (walk a d i)
  rw [show (walk a d (i+1+1) + walk a d i) / 2 = walk a d (i+1) by
    simp only [walk_step]
    ring] at h
  unfold gridWeight
  rw [mul_mul_mul_comm, mul_mul_mul_comm _ (g _) _ (g _), ← pow_two (g _)]
  refine mul_le_mul ?_ h (mul_nonneg (hg.pos _).le (hg.pos _).le) (by positivity)
  rw [mul_mul_mul_comm, mul_mul_mul_comm d _ d, ← Real.exp_add, ← Real.exp_add, walk_step]
  simp only [walk_step, neg_add, add_left_comm, add_comm, le_refl]

def sampleCost (τ a d : ℝ) (i : ℕ) := τ * Real.exp (-d) * softplus (walk a d i)

variable {τ : ℝ}

theorem sampleCost_step (hτ : τ ∈ Set.Icc (0:ℝ) 1) (a : ℝ) (hd : 0 < d) (i : ℕ) :
    sampleCost τ a d i ≤ sampleCost τ a d (i+1) ∧
    sampleCost τ a d (i+1) - sampleCost τ a d i ≤ 1 - Real.exp (-d) := by
  have h := softplus_step hd (walk a d i)
  have hp := mul_nonneg hτ.1 (Real.exp_pos (-d)).le
  unfold sampleCost
  rw [walk_step, ← mul_sub]
  refine ⟨mul_le_mul_of_nonneg_left h.1 hp, (mul_le_mul_of_nonneg_left h.2 hp).trans ?_⟩
  refine (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (Real.exp_pos (-d)).le hτ.2) hd.le).trans ?_
  rw [Real.exp_neg, inv_mul_eq_div, le_sub_iff_add_le, ← one_div (Real.exp d),
    ← add_div, div_le_iff₀ (Real.exp_pos d), one_mul]
  exact Real.add_one_le_exp d

theorem grid_node (a d : ℝ) (i : ℕ) :
    node (Real.exp (-a)) (Real.exp (-d)^i) = logistic (walk a d i) ∧
    Real.exp (-walk a d i) * damp (Real.exp (-a)) (Real.exp (-d)^i) =
      logistic (walk a d i) := by
  have h : Real.exp (-a) * Real.exp (-d)^i = Real.exp (-walk a d i) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, walk, mul_neg, neg_add]
  rw [node, damp, h, Real.exp_neg, logistic]
  have hp := Real.exp_pos (walk a d i)
  rw [mul_one_div, and_self]
  field_simp
  exact add_comm _ _

def termProfile (g : ℝ → ℝ) (m : ℕ) (x : ℝ) := g x * logistic x * logistic x ^ m

theorem coeff_grid (g f : ℝ → ℝ) (a d : ℝ) (n m : ℕ) :
    coeff m (affineTransform (Real.exp (-a)) (Real.exp (-d)) (gridWeight g a d) n
      (fun i => f (walk a d i))) =
      ∑ i ∈ range (n+1), d * (f (walk a d i) * termProfile g m (walk a d i)) := by
  rw [affine_coeff]
  refine sum_congr rfl fun i _ => ?_
  rw [gridWeight, termProfile, (grid_node a d i).1]
  linear_combination d * g (walk a d i) * f (walk a d i) * logistic (walk a d i)^m *
    (grid_node a d i).2

def windowSeries (g f : ℝ → ℝ) (a b : ℝ) : PS :=
  PowerSeries.mk fun m => ∫ x in a..b, f x * termProfile g m x

theorem Profile.term_cont (hg : Profile g) (m : ℕ) : Continuous (termProfile g m) :=
  (hg.cont.mul logistic_continuous).mul (logistic_continuous.pow m)

theorem Profile.lim_window (hg : Profile g) (hab : a < b) {f : ℝ → ℝ} (hf : Continuous f)
    {r : ℕ → ℝ} {c : ℝ} (hr : Tendsto r atTop (𝓝 c)) :
    Tendsto (fun n => affineTransform (Real.exp (-a)) (Real.exp (-width a b n))
        (gridWeight g a (width a b n)) n (fun i => r n * f (walk a (width a b n) i))) atTop
      (𝓝 (windowSeries g (fun x => c * f x) a b)) := by
  refine (tendsto_iff_coeff_tendsto ℝ _ _ _).mpr fun m => ?_
  have h := hr.mul (riemann_walk hab (hf.mul (hg.term_cont m)))
  rw [windowSeries, coeff_mk]
  simp only [mul_assoc c, intervalIntegral.integral_const_mul]
  refine h.congr fun n => ?_
  rw [coeff_grid g (fun x => r n * f x), mul_sum]
  simp only [Pi.mul_apply, mul_left_comm, mul_assoc]

theorem Profile.term_pos (hg : Profile g) (m : ℕ) (x : ℝ) : 0 < termProfile g m x :=
  mul_pos (mul_pos (hg.pos x) (logistic_inside x).pos) (pow_pos (logistic_inside x).pos m)

theorem Profile.window_pos (hg : Profile g) (hab : a < b) :
    0 < constantCoeff (windowSeries g 1 a b) := by
  simp only [← coeff_zero_eq_constantCoeff_apply, windowSeries, coeff_mk, Pi.one_apply,
    one_mul]
  exact intervalIntegral.integral_pos hab (hg.term_cont 0).continuousOn
    (fun x _ => (hg.term_pos 0 x).le) ⟨a, ⟨le_rfl, hab.le⟩, hg.term_pos 0 a⟩

theorem Profile.window (hg : Profile g) (hab : a < b) (hτ : τ ∈ Set.Icc (0:ℝ) 1) :
    Hausdorff (exponential (centerQuot (windowSeries g 1 a b)
      (windowSeries g (fun x => τ * softplus x) a b))) := by
  have hr : Tendsto (fun n => Real.exp (-width a b n)) atTop (𝓝 1) := by
    simpa using (width_lim a b).neg.rexp
  have hf := hg.lim_window hab (f := fun _ => (1:ℝ)) continuous_const
    (tendsto_const_nhds (x := (1:ℝ)) (f := atTop (α := ℕ)))
  simp only [one_mul] at hf
  have hm := hg.lim_window hab softplus_continuous (hr.const_mul τ)
  simp only [mul_one] at hm
  refine lim_affine hr hf hm (hg.window_pos hab).ne' fun n => ?_
  have hd := width_pos hab n
  have hq : Inside (Real.exp (-width a b n)) :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd)⟩
  exact ⟨hq, affine_approx (hg.grid a hd) hq (Real.exp_pos _) n (sampleCost_step hτ a hd)⟩

def profileSeries (g f : ℝ → ℝ) : PS :=
  PowerSeries.mk fun m => ∫ x, f x * termProfile g m x

theorem Profile.full (hg : Profile g)
    (hi : ∀ m, Integrable (termProfile g m))
    (hs : ∀ m, Integrable (fun x => softplus x * termProfile g m x))
    (hτ : τ ∈ Set.Icc (0:ℝ) 1) :
    Hausdorff (exponential (centerQuot (profileSeries g 1)
      (profileSeries g (fun x => τ * softplus x)))) := by
  let a (x : ℝ) := -x
  have hf : Tendsto (fun x : ℝ => windowSeries g 1 (a x) x) atTop
      (𝓝 (profileSeries g 1)) := by
    refine (tendsto_iff_coeff_tendsto ℝ _ _ _).mpr fun m => ?_
    simpa only [profileSeries, windowSeries, coeff_mk, Pi.one_apply, one_mul, a, id_eq] using!
      intervalIntegral_tendsto_integral (hi m) tendsto_neg_atTop_atBot tendsto_id
  have hm : Tendsto (fun x : ℝ => windowSeries g (fun y => τ * softplus y) (a x) x) atTop
      (𝓝 (profileSeries g (fun y => τ * softplus y))) := by
    refine (tendsto_iff_coeff_tendsto ℝ _ _ _).mpr fun m => ?_
    simpa only [profileSeries, windowSeries, coeff_mk, mul_assoc, a, id_eq] using!
      intervalIntegral_tendsto_integral ((hs m).const_mul τ) tendsto_neg_atTop_atBot tendsto_id
  refine lim_center_exp hf hm ?_ ((eventually_gt_atTop 0).mono fun x hx =>
    hg.window (neg_lt_self hx) hτ)
  simp only [profileSeries, ← coeff_zero_eq_constantCoeff_apply, coeff_mk, Pi.one_apply, one_mul]
  exact (integral_pos_of_integrable_nonneg_nonzero (hg.term_cont 0) (hi 0)
    (fun _ => (hg.term_pos 0 _).le) (hg.term_pos 0 0).ne').ne'

end MirrorPeriods.Moments
