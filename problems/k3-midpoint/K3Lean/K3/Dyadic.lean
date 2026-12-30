import K3.Convergence

/-!
Finite-scale tests for the actual midpoint weights. No continuum potential,
comparison diagram or Green function appears in either observable.
-/
open Filter
noncomputable section
namespace K3.Dyadic

def a (r : ℕ) := atMid (sample r)
def B (r : ℕ) := Real.log (sampleScale r) / sampleScale r ^ 2
def H (r : ℕ) := sampleScale r ^ 2 * (a r - a (r+1))
def D (r : ℕ) := (3 * Real.log (sampleScale r) - Real.log 2) / 4
def slope (r : ℕ) := H r / D r
def E (r : ℕ) := 4 / (3 * Real.log 2) * (H (r+1) - H r)

theorem scale_succ (r : ℕ) : sampleScale (r+1) = 2 * sampleScale r := by
  unfold sampleScale
  rw [pow_succ]
  ring

theorem scale_gt (r : ℕ) : 2 < sampleScale r := by
  have h := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := r)
  unfold sampleScale
  linarith

theorem log_succ (r : ℕ) :
    Real.log (sampleScale (r+1)) = Real.log 2 + Real.log (sampleScale r) := by
  have hk : 0 < sampleScale r := by linarith [scale_gt r]
  rw [scale_succ, Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hk.ne']

theorem log_pos (r : ℕ) : 0 < Real.log (sampleScale r) :=
  Real.log_pos (by linarith [scale_gt r])

theorem B_pos (r : ℕ) : 0 < B r :=
  div_pos (log_pos r) (by unfold sampleScale; positivity)

theorem B_limit : Tendsto B atTop (nhds 0) := by
  unfold B
  simpa only [Function.comp_def, scale_sample, sampleScale] using
    log_over_square.comp sample_tendsto

theorem D_pos (r : ℕ) : 0 < D r := by
  unfold D
  linarith [log_pos r, Real.log_le_log (by norm_num : (0:ℝ) < 2) (scale_gt r).le]

theorem D_top : Tendsto D atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [(Real.tendsto_log_atTop.comp sampleScale_tendsto).eventually
    (eventually_ge_atTop ((4*b + Real.log 2) / 3))] with r hr
  change _ ≤ Real.log (sampleScale r) at hr
  unfold D
  linarith

theorem D_step (r : ℕ) : D (r+1) - D r = 3 * Real.log 2 / 4 := by
  unfold D
  rw [log_succ]
  ring

theorem B_step (r : ℕ) :
    B r - B (r+1) = D r / sampleScale r ^ 2 := by
  have hk : 0 < sampleScale r := by linarith [scale_gt r]
  unfold B D
  rw [log_succ, scale_succ]
  field_simp
  ring

theorem B_step_pos (r : ℕ) : 0 < B r - B (r+1) := by
  rw [B_step]
  exact div_pos (D_pos r) (by unfold sampleScale; positivity)

theorem slope_eq (r : ℕ) :
    slope r = (a r - a (r+1)) / (B r - B (r+1)) := by
  have hk : 0 < sampleScale r := by linarith [scale_gt r]
  rw [B_step, slope, H, div_div_eq_mul_div, mul_comm]

theorem rate_eq (r : ℕ) :
    sampledRate limitWeight r = (a r - limitWeight) / B r := by
  rw [sampledRate, B, div_div_eq_mul_div, mul_comm]
  rfl

theorem E_eq (r : ℕ) :
    E r = (H (r+1) - H r) / (D (r+1) - D r) := by
  rw [E, D_step, div_div_eq_mul_div, mul_comm]
  ring

/-- A one-sided inequality for every future difference gives exactly the
same inequality for the error. The limit at infinity is used here. -/
theorem tail_upper {r : ℕ} {c : ℝ} (h : ∀ j ≥ r, slope j ≤ c) :
    sampledRate limitWeight r ≤ c := by
  have bound (n : ℕ) (hn : r ≤ n) : a r - a n ≤ c * (B r - B n) := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have u := h n hn
      rw [slope_eq, div_le_iff₀ (B_step_pos n)] at u
      linarith
  have ha : Tendsto a atTop (nhds limitWeight) := sample_convergence
  have q := le_of_tendsto_of_tendsto
    ((tendsto_const_nhds (x := a r)).sub ha)
    ((tendsto_const_nhds (x := c)).mul ((tendsto_const_nhds (x := B r)).sub B_limit))
    ((eventually_ge_atTop r).mono bound)
  rw [rate_eq, div_le_iff₀ (B_pos r)]
  simpa only [sub_zero] using q

theorem tail_lower {r : ℕ} {c : ℝ} (h : ∀ j ≥ r, c ≤ slope j) :
    c ≤ sampledRate limitWeight r := by
  have bound (n : ℕ) (hn : r ≤ n) : c * (B r - B n) ≤ a r - a n := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have u := h n hn
      rw [slope_eq, le_div_iff₀ (B_step_pos n)] at u
      linarith
  have ha : Tendsto a atTop (nhds limitWeight) := sample_convergence
  have q := le_of_tendsto_of_tendsto
    ((tendsto_const_nhds (x := c)).mul ((tendsto_const_nhds (x := B r)).sub B_limit))
    ((tendsto_const_nhds (x := a r)).sub ha)
    ((eventually_ge_atTop r).mono bound)
  rw [rate_eq, le_div_iff₀ (B_pos r)]
  simpa only [sub_zero] using q

theorem of_slope_limit {c : ℝ} (h : Tendsto slope atTop (nhds c)) :
    Tendsto (sampledRate limitWeight) atTop (nhds c) := by
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp h (ε/2) (half_pos he)
  refine ⟨N, fun n hn => ?_⟩
  have hx (j : ℕ) (hj : n ≤ j) := abs_lt.mp (Real.dist_eq _ _ ▸ hN j (hn.trans hj) :
    |slope j - c| < ε/2)
  have hu := tail_upper (r := n) (c := c + ε/2) (fun j hj => by linarith [(hx j hj).2])
  have hl := tail_lower (r := n) (c := c - ε/2) (fun j hj => by linarith [(hx j hj).1])
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem B_halves (r : ℕ) : 2 * B (r+1) ≤ B r := by
  have hk : 0 < sampleScale r := by linarith [scale_gt r]
  unfold B
  rw [log_succ, scale_succ]
  field_simp
  linarith [Real.log_le_log (by norm_num : (0:ℝ) < 2) (scale_gt r).le]

theorem slope_error (r : ℕ) (c : ℝ) :
    (slope r - c) * (B r - B (r+1)) =
      (sampledRate limitWeight r - c) * B r -
      (sampledRate limitWeight (r+1) - c) * B (r+1) := by
  rw [slope_eq, rate_eq, rate_eq, sub_mul, sub_mul (_ / B r), sub_mul (_ / B (r+1)),
    div_mul_cancel₀ _ (B_step_pos r).ne', div_mul_cancel₀ _ (B_pos r).ne',
    div_mul_cancel₀ _ (B_pos (r+1)).ne']
  ring

theorem slope_limit_iff (c : ℝ) : Tendsto slope atTop (nhds c) ↔
    Tendsto (sampledRate limitWeight) atTop (nhds c) := by
  refine ⟨of_slope_limit, fun h => Metric.tendsto_atTop.mpr ?_⟩
  intro ε he
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp h (ε/3) (by positivity)
  refine ⟨N, fun r hr => ?_⟩
  have hx (j : ℕ) (hj : N ≤ j) :
      |(sampledRate limitWeight j - c) * B j| < ε/3 * B j := by
    rw [abs_mul, abs_of_pos (B_pos j), ← Real.dist_eq]
    exact mul_lt_mul_of_pos_right (hN j hj) (B_pos j)
  rw [Real.dist_eq, ← mul_lt_mul_iff_left₀ (B_step_pos r)]
  conv_lhs => rw [← abs_of_pos (B_step_pos r), ← abs_mul, slope_error]
  exact (abs_sub _ _).trans_lt ((add_lt_add (hx r hr) (hx (r+1) (by omega))).trans_le
    (by linarith only [mul_le_mul_of_nonneg_left (B_halves r) he.le]))

theorem problem_one_iff_slope : ProblemOne ↔ Tendsto slope atTop (nhds lead) :=
  (show ProblemOne ↔ Tendsto (sampledRate limitWeight) atTop (nhds lead)
    from ⟨fun h => h.2.1, fun h => ⟨midpoint_convergence, h, lead_neg⟩⟩).trans
      (slope_limit_iff lead).symm

theorem D_step_pos (r : ℕ) : 0 < D (r+1) - D r := by
  rw [D_step]
  have : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity

theorem slope_upper {c d : ℝ} (h : ∀ᶠ j in atTop, E j ≤ c) (hd : c < d) :
    ∀ᶠ j in atTop, slope j ≤ d := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  have bound (n : ℕ) (hn : N ≤ n) : H n - c * D n ≤ H N - c * D N := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      have u := hN n hn
      rw [E_eq, div_le_iff₀ (D_step_pos n)] at u
      linarith
  filter_upwards [eventually_ge_atTop N, D_top.eventually
    (eventually_ge_atTop ((H N - c * D N) / (d - c)))] with n hn hlarge
  rw [div_le_iff₀ (sub_pos.mpr hd)] at hlarge
  rw [slope, div_le_iff₀ (D_pos n)]
  linarith [bound n hn]

theorem slope_lower {c d : ℝ} (h : ∀ᶠ j in atTop, c ≤ E j) (hd : d < c) :
    ∀ᶠ j in atTop, d ≤ slope j := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  have bound (n : ℕ) (hn : N ≤ n) : H N - c * D N ≤ H n - c * D n := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      have u := hN n hn
      rw [E_eq, le_div_iff₀ (D_step_pos n)] at u
      linarith
  filter_upwards [eventually_ge_atTop N, D_top.eventually
    (eventually_ge_atTop ((c * D N - H N) / (c - d)))] with n hn hlarge
  rw [div_le_iff₀ (sub_pos.mpr hd)] at hlarge
  rw [slope, le_div_iff₀ (D_pos n)]
  linarith [bound n hn]

/-- The three-level estimator from the problem document provides a sufficient test. -/
theorem of_estimator_limit {c : ℝ} (h : Tendsto E atTop (nhds c)) :
    Tendsto (sampledRate limitWeight) atTop (nhds c) := by
  apply of_slope_limit
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hu := slope_upper
    ((h.eventually (gt_mem_nhds (show c < c + ε/3 by linarith))).mono fun _ hx => le_of_lt hx)
    (show c + ε/3 < c + ε/2 by linarith)
  have hl := slope_lower
    ((h.eventually (lt_mem_nhds (show c - ε/3 < c by linarith))).mono fun _ hx => le_of_lt hx)
    (show c - ε/2 < c - ε/3 by linarith)
  filter_upwards [hu, hl] with n hn hm
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem problem_one_of_estimator (h : Tendsto E atTop (nhds lead)) : ProblemOne :=
  ⟨midpoint_convergence, of_estimator_limit h, lead_neg⟩

/-- Even without convergence, an eventual one-sided bound suffices. -/
theorem rate_upper {c d : ℝ} (h : ∀ᶠ j in atTop, E j ≤ c) (hd : c < d) :
    ∀ᶠ j in atTop, sampledRate limitWeight j ≤ d := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (slope_upper h hd)
  exact (eventually_ge_atTop N).mono fun n hn => tail_upper fun j hj => hN j (hn.trans hj)

theorem divergence_of_estimator {c : ℝ} (hc : c < 0) (h : ∀ᶠ j in atTop, E j ≤ c) :
    Tendsto (fun r => sampleScale r ^ 2 * (a r - limitWeight)) atTop atBot := by
  have hlog : Tendsto (fun r => Real.log (sampleScale r)) atTop atTop :=
    Real.tendsto_log_atTop.comp sampleScale_tendsto
  have ht := (tendsto_const_nhds (x := c/2)).neg_mul_atTop (by linarith : c/2 < 0) hlog
  refine tendsto_atBot_mono' _ ?_ ht
  filter_upwards [rate_upper h (show c < c/2 by linarith)] with r hr
  exact (div_le_iff₀ (log_pos r)).mp hr

end K3.Dyadic
