module

public import MirrorPeriods.SunsetExtra.WedgeOrder

/-!
# Analytic inversion after removing the logarithmic remainder
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open MeasureTheory Filter
open scoped Topology

open Real Metric
variable {n : ℕ} {c : ℝ} {v : ℂ}

def jetNormal (n : ℕ) (z : ℂ) := z * Complex.exp (logJet n z - sourceLog n 1)

def inverseError (n : ℕ) (v : ℂ) := logTail n (normalInverse n v)

def intermediate (n : ℕ) (v : ℂ) := jetNormal n (normalInverse n v)

theorem jetNormal_analytic (n : ℕ) : AnalyticAt ℂ (jetNormal n) 1 := by
  exact analyticAt_id.mul (((logJet_analytic n 1).sub analyticAt_const).cexp)

theorem jetNormal_one (n : ℕ) : jetNormal n 1 = 1 := by
  simp [jetNormal,logJet_one]

theorem jetNormal_deriv (hn : 4 ≤ n) : deriv (jetNormal n) 1 = (reciprocalMean n:ℂ) := by
  have h := (hasDerivAt_id' (1:ℂ)).mul ((logJet_deriv n 1).sub_const (sourceLog n 1)).cexp
  change deriv ((fun z : ℂ => z) * fun z => Complex.exp (logJet n z - sourceLog n 1)) 1 = _
  rw [h.deriv]
  simp [slopeJet_one hn,logJet_one]

theorem jetNormal_ne (hn : 4 ≤ n) : deriv (jetNormal n) 1 ≠ 0 := by
  rw [jetNormal_deriv hn]; exact mean_ne hn

def jetInverse (hn : 4 ≤ n) :=
  (jetNormal_analytic n).hasStrictDerivAt.localInverse _ _ _ (jetNormal_ne hn)

theorem jetInverse_left (hn : 4 ≤ n) :
    ∀ᶠ z in 𝓝 1, jetInverse hn (jetNormal n z) = z := by
  exact (jetNormal_analytic n).hasStrictDerivAt.eventually_left_inverse (jetNormal_ne hn)

theorem jetInverse_one (hn : 4 ≤ n) : jetInverse hn 1 = 1 := by
  simpa only [jetNormal_one] using (jetInverse_left hn).self_of_nhds

theorem jetInverse_analytic (hn : 4 ≤ n) : AnalyticAt ℂ (jetInverse hn) 1 := by
  rw [← jetNormal_one n]
  apply (analyticAt_comp_iff_of_deriv_ne_zero (jetNormal_analytic n) (jetNormal_ne hn)).mp
  exact analyticAt_id.congr ((jetInverse_left hn).mono fun _ h => h.symm)

theorem jetInverse_deriv (hn : 4 ≤ n) :
    deriv (jetInverse hn) 1 = (reciprocalMean n:ℂ)⁻¹ := by
  have h := (jetNormal_analytic n).hasStrictDerivAt.to_local_left_inverse (jetNormal_ne hn) (jetInverse_left hn)
  simpa only [jetNormal_one,jetNormal_deriv hn] using h.hasDerivAt.deriv

theorem intermediate_formula (hn : 4 ≤ n) (hr : WedgeRegular n c) (hv : v ∈ wedge c) :
    intermediate n v = v * Complex.exp (-inverseError n v) := by
  have he := normal_normalInverse hn hr hv
  rw [normal_formula hn] at he
  conv_rhs => lhs; rw [← he]
  rw [intermediate,jetNormal,inverseError,logTail,mul_assoc,← Complex.exp_add]
  congr 2; ring

theorem intermediate_left (hn : 4 ≤ n) (hr : WedgeRegular n c) :
    ∀ᶠ v in 𝓝[wedge c] (1:ℂ), jetInverse hn (intermediate n v) = normalInverse n v := by
  exact (normalInverse_tendsto hn hr).eventually (jetInverse_left hn)

theorem inverseError_order (hn : 4 ≤ n) (hr : WedgeRegular n c) :
    WedgeOrder c (inverseError n) (beta n) := by
  have hB := tailBound_nn n
  refine ⟨tailBound n * 2^beta n,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,normalInverse_bound hn hr] with v hv hh
  apply (logTail_bound hn (normalInverse_cap hn hr hv)).trans
  rw [mul_assoc,← Real.mul_rpow (by norm_num) (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow (norm_nonneg _) hh (zero_le_one.trans (one_le_beta hn))) hB

private theorem exp_remainder {f : ℂ → ℂ} {p : ℝ} (hf : WedgeOrder c f p) (hp : 1 ≤ p) :
    WedgeOrder c (fun v => v * Complex.exp (-f v) - v + f v) (p+1) := by
  have h : AnalyticAt ℂ Complex.exp 0 := analyticAt_id.cexp
  have h₁ : WedgeOrder c (fun v => -f v - 0) p := by simpa only [sub_zero] using hf.neg
  have hp' := zero_lt_one.trans_le hp
  have h₂ := WedgeOrder.taylor_center h h₁ hp'
  simp only [Complex.deriv_exp,Complex.exp_zero,one_mul,sub_zero,sub_neg_eq_add] at h₂
  have h₃ := WedgeOrder.analytic_comp (x := fun v => -f v) (y := fun _ => 0)
    h (hf.neg.tendsto hp') tendsto_const_nhds h₁
  simp only [Complex.exp_zero] at h₃
  apply ((h₂.mono (show p+1 ≤ p+p by linarith)).add (h₃.mul (WedgeOrder.id c))).congr
  exact Eventually.of_forall fun v => by ring

theorem intermediate_remainder (hn : 4 ≤ n) (hr : WedgeRegular n c) :
    WedgeOrder c (fun v => intermediate n v - v + inverseError n v) (beta n + 1) := by
  apply (exp_remainder (inverseError_order hn hr) (one_le_beta hn)).congr
  filter_upwards [self_mem_nhdsWithin] with v hv
  rw [intermediate_formula hn hr hv]

theorem intermediate_diff (hn : 4 ≤ n) (hr : WedgeRegular n c) :
    WedgeOrder c (fun v => intermediate n v - v) (beta n) := by
  have h := (intermediate_remainder hn hr).mono (le_add_of_nonneg_right zero_le_one)
  simpa only [add_sub_cancel_right] using h.sub (inverseError_order hn hr)

theorem intermediate_order (hn : 4 ≤ n) (hr : WedgeRegular n c) :
    WedgeOrder c (fun v => intermediate n v - 1) 1 := by
  have h := (intermediate_diff hn hr).mono (one_le_beta hn)
  simpa only [sub_add_sub_cancel] using h.add (WedgeOrder.id c)

/-- Compositional inversion initially leaves the logarithmic error evaluated
at the full inverse. -/
theorem implicit_order (hn : 4 ≤ n) (hr : WedgeRegular n c) :
    WedgeOrder c (fun v => normalInverse n v - jetInverse hn v +
      (reciprocalMean n:ℂ)⁻¹ * inverseError n v) (beta n + 1) := by
  have h := WedgeOrder.taylor (x := intermediate n) (y := id) (jetInverse_analytic hn)
    (intermediate_order hn hr) (WedgeOrder.id c) zero_lt_one (intermediate_diff hn hr)
  rw [jetInverse_deriv hn] at h
  apply (h.add ((intermediate_remainder hn hr).const_mul (reciprocalMean n:ℂ)⁻¹)).congr
  filter_upwards [intermediate_left hn hr] with v hv
  rw [hv,id_eq]
  ring

theorem normalInverse_jet_diff (hn : 4 ≤ n) (hr : WedgeRegular n c) :
    WedgeOrder c (fun v => normalInverse n v - jetInverse hn v) (beta n) := by
  have h := (implicit_order hn hr).mono (le_add_of_nonneg_right zero_le_one)
  simpa only [add_sub_cancel_right] using h.sub ((inverseError_order hn hr).const_mul (reciprocalMean n:ℂ)⁻¹)

theorem normalInverse_affine_diff (hn : 4 ≤ n) (hr : WedgeRegular n c) :
    WedgeOrder c (fun v => normalInverse n v - affinePreimage n v) (1+1/4) := by
  have h := WedgeOrder.taylor_center (x := id) (jetInverse_analytic hn) (WedgeOrder.id c) zero_lt_one
  rw [jetInverse_one hn,jetInverse_deriv hn] at h
  apply (((normalInverse_jet_diff hn hr).mono (beta_ge hn)).add (h.mono (by norm_num))).congr
  refine Eventually.of_forall fun v => ?_
  rw [affinePreimage,id_eq]
  ring

end MirrorPeriods.Sunset
