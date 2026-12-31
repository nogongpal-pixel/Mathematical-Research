module

public import MirrorPeriods.MomentsExtra.Composition

/-!
# Exponential profiles for the beta factors and integration by parts
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Moments

open Finset PowerSeries Filter
open scoped Topology
open MeasureTheory


def rawBeta (a x : ℝ) := Real.exp ((1-a)*x)
def betaNorm (a : ℝ) := total (termProfile (rawBeta a) 0)
def betaProfile (a x : ℝ) := rawBeta a x / betaNorm a

variable {a : ℝ}

theorem raw_profile (ha : Inside a) : Profile (rawBeta a) := by
  refine ⟨fun x => Real.exp_pos _, Real.continuous_exp.comp (continuous_const.mul continuous_id),
    fun _ _ h => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h ha.sub.le), fun x y => ?_⟩
  rw [rawBeta, rawBeta, rawBeta, sq, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linarith

theorem raw_le_left (ha : Inside a) (m : ℕ) (x : ℝ) :
    termProfile (rawBeta a) m x ≤ Real.exp ((1-a)*x) := by
  have h := logistic_inside x
  exact (mul_le_of_le_one_right
    (mul_nonneg ((raw_profile ha).pos x).le h.pos.le)
    (pow_le_one₀ h.pos.le h.lt.le)).trans
      (mul_le_of_le_one_right ((raw_profile ha).pos x).le h.lt.le)

theorem raw_le_right (ha : Inside a) (m : ℕ) (x : ℝ) :
    termProfile (rawBeta a) m x ≤ Real.exp (-a*x) := by
  have h := logistic_inside x
  refine (mul_le_of_le_one_right
    (mul_nonneg ((raw_profile ha).pos x).le h.pos.le)
    (pow_le_one₀ h.pos.le h.lt.le)).trans ?_
  rw [rawBeta, logistic, mul_one_div, div_le_iff₀ (by positivity),
    mul_add, mul_one, ← Real.exp_add, show -a*x + x = (1-a)*x by ring]
  exact le_add_of_nonneg_left (Real.exp_pos _).le

theorem raw_integrable (ha : Inside a) (m : ℕ) :
    Integrable (termProfile (rawBeta a) m) := by
  have hg := raw_profile ha
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0:ℝ)), integrableOn_union]
  constructor
  · exact (integrableOn_exp_mul_Iic ha.sub 0).mono'
      (hg.term_cont m).aestronglyMeasurable (ae_of_all _ fun x =>
        (Real.norm_of_nonneg (hg.term_pos m x).le).trans_le (raw_le_left ha m x))
  exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha.pos) 0).mono'
    (hg.term_cont m).aestronglyMeasurable (ae_of_all _ fun x =>
      (Real.norm_of_nonneg (hg.term_pos m x).le).trans_le (raw_le_right ha m x))

theorem softplus_bound {d : ℝ} (hd : 0 < d) (x : ℝ) :
    softplus x ≤ 1 + Real.exp (d*x) / d := by
  have hm : softplus 0 ≤ 1 := by
    simpa [softplus] using Real.log_le_sub_one_of_pos (x := 1 + Real.exp 0) (by positivity)
  rcases le_or_gt x 0 with hx | hx
  · exact ((softplus_mono hx).trans hm).trans (le_add_of_nonneg_right (by positivity))
  have ht : x ≤ Real.exp (d*x) / d := by
    rw [le_div_iff₀ hd, mul_comm]
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  rw [softplus_reflect]
  exact (add_comm _ _).trans_le (add_le_add
    ((softplus_mono (neg_nonpos.mpr hx.le)).trans hm) ht)

theorem raw_log_integrable (ha : Inside a) (m : ℕ) {d k : ℝ}
    (hd : 0 < d) (hk : Inside (a - d*k)) :
    Integrable (fun x => softplus (k*x) * termProfile (rawBeta a) m x) := by
  have hg := raw_profile ha
  refine ((raw_integrable ha m).add ((raw_integrable hk m).div_const d)).mono'
    (((softplus_continuous.comp (continuous_const.mul continuous_id)).mul
      (hg.term_cont m)).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (mul_pos (softplus_pos _) (hg.term_pos _ _)).le]
  refine (mul_le_mul_of_nonneg_right (softplus_bound hd _) (hg.term_pos _ _).le).trans_eq ?_
  have ht : Real.exp (d*k*x) * rawBeta a x = rawBeta (a-d*k) x := by
    rw [rawBeta, rawBeta, ← Real.exp_add]
    congr 1
    ring
  simp only [Pi.add_apply, termProfile, add_mul, one_mul, div_mul_eq_mul_div, ← mul_assoc, ht]

theorem betaNorm_pos (ha : Inside a) : 0 < betaNorm a :=
  Density.total_pos ⟨(raw_profile ha).term_pos 0, (raw_profile ha).term_cont 0,
    raw_integrable ha 0⟩

theorem beta_profile (ha : Inside a) : Profile (betaProfile a) := by
  have hp := betaNorm_pos ha
  have hf := raw_profile ha
  refine ⟨fun x => div_pos (hf.pos x) hp, hf.cont.div_const _,
    fun _ _ h => div_le_div_of_nonneg_right (hf.mono h) hp.le, fun x y => ?_⟩
  rw [betaProfile, betaProfile, betaProfile, div_mul_div_comm, div_pow, sq (betaNorm a)]
  exact div_le_div_of_nonneg_right (hf.mid x y) (mul_pos hp hp).le

theorem term_beta (a : ℝ) (m : ℕ) :
    termProfile (betaProfile a) m = fun x => termProfile (rawBeta a) m x / betaNorm a := by
  ext x
  simp only [termProfile, betaProfile, div_mul_eq_mul_div]

theorem beta_integrable (ha : Inside a) (m : ℕ) :
    Integrable (termProfile (betaProfile a) m) := by
  simpa only [term_beta] using (raw_integrable ha m).div_const (betaNorm a)

theorem beta_log_integrable (ha : Inside a) (m : ℕ) :
    Integrable (logTerm (betaProfile a) m) := by
  have h : Inside (a - a/2*1) :=
    ⟨by linarith only [ha.pos], by linarith only [ha.lt]⟩
  unfold logTerm
  simpa only [one_mul, term_beta, ← mul_div_assoc] using!
    (raw_log_integrable ha m (half_pos ha.pos) h).div_const (betaNorm a)

theorem beta_reflect_integrable (ha : Inside a) (m : ℕ) :
    Integrable (fun x => softplus (-x) * termProfile (betaProfile a) m x) := by
  have h : Inside (a - (1-a)/2*(-1)) :=
    ⟨by linarith only [ha.pos], by linarith only [ha.lt]⟩
  simpa only [neg_one_mul, term_beta, ← mul_div_assoc] using!
    (raw_log_integrable ha m (half_pos ha.sub) h).div_const (betaNorm a)

theorem beta_total (ha : Inside a) :
    total (termProfile (betaProfile a) 0) = 1 := by
  rw [term_beta, total, integral_div]
  exact div_self (betaNorm_pos ha).ne'

theorem beta_deriv (a x : ℝ) :
    HasDerivAt (betaProfile a) (betaProfile a x * (1-a)) x := by
  have h := ((hasDerivAt_id' x).const_mul (1-a)).exp.div_const (betaNorm a)
  simpa only [mul_one, betaProfile, rawBeta, div_mul_eq_mul_div] using! h

theorem beta_term_deriv (a x : ℝ) (m : ℕ) :
    HasDerivAt (termProfile (betaProfile a) m)
      (((m:ℝ)+1) * termProfile (betaProfile a) (m+1) x -
        (a+m) * termProfile (betaProfile a) m x) x := by
  have h := (beta_deriv a x).fun_mul ((logistic_deriv x).pow (m+1))
  simp only [Nat.add_sub_cancel, Nat.cast_succ, Pi.pow_apply, pow_succ] at h
  have he : termProfile (betaProfile a) m =
      fun y => betaProfile a y * (logistic y ^ m * logistic y) := by
    ext y
    simp [termProfile, mul_assoc, mul_comm]
  rw [he]
  convert h using 1
  simp only [termProfile, pow_succ]
  ring

theorem beta_log_deriv (a x : ℝ) (m : ℕ) :
    HasDerivAt (logTerm (betaProfile a) m)
      ((((m:ℝ)+1) * logTerm (betaProfile a) (m+1) x - (a+m) * logTerm (betaProfile a) m x)
      + (termProfile (betaProfile a) m x - termProfile (betaProfile a) (m+1) x)) x := by
  have h := (softplus_deriv x).fun_mul (beta_term_deriv a x m)
  convert! h using 1
  simp only [logTerm, termProfile, pow_succ]
  ring

theorem beta_recurrence (ha : Inside a) (m : ℕ) :
    ((m:ℝ)+1) * total (termProfile (betaProfile a) (m+1)) -
      (a+m) * total (termProfile (betaProfile a) m) = 0 := by
  have h1 := (beta_integrable ha (m+1)).const_mul ((m:ℝ)+1)
  have h2 := (beta_integrable ha m).const_mul (a+m)
  have h := integral_eq_zero_of_hasDerivAt_of_integrable
    (fun x => beta_term_deriv a x m) (h1.sub h2) (beta_integrable ha m)
  simpa only [integral_sub h1 h2, integral_const_mul, total] using! h

theorem beta_log_recurrence (ha : Inside a) (m : ℕ) :
    (((m:ℝ)+1) * total (logTerm (betaProfile a) (m+1)) -
      (a+m) * total (logTerm (betaProfile a) m)) +
      (total (termProfile (betaProfile a) m) -
        total (termProfile (betaProfile a) (m+1))) = 0 := by
  have h1 := (beta_log_integrable ha (m+1)).const_mul ((m:ℝ)+1)
  have h2 := (beta_log_integrable ha m).const_mul (a+m)
  have hi := (beta_integrable ha m).sub (beta_integrable ha (m+1))
  have h := integral_eq_zero_of_hasDerivAt_of_integrable
    (fun x => beta_log_deriv a x m) ((h1.sub h2).add hi) (beta_log_integrable ha m)
  erw [integral_add (h1.sub h2) hi] at h
  simpa only [Pi.sub_apply, integral_sub h1 h2,
    integral_sub (beta_integrable ha m) (beta_integrable ha (m+1)),
    integral_const_mul, total] using! h

theorem beta_moment (ha : Inside a) (m : ℕ) :
    total (termProfile (betaProfile a) m) = poch a m := by
  induction m with
  | zero => simpa using beta_total ha
  | succ m ih =>
  have h := beta_recurrence ha m
  rw [ih] at h
  rw [poch, prod_range_succ, ← poch, ← mul_div_assoc,
    eq_div_iff (by positivity)]
  linarith only [h]

def betaMean (a : ℝ) := total (logTerm (betaProfile a) 0)

theorem beta_log_moment (ha : Inside a) (m : ℕ) :
    total (logTerm (betaProfile a) m) = poch a m * (betaMean a - harm a m) := by
  induction m with
  | zero => simp [betaMean]
  | succ m ih =>
  have h := beta_log_recurrence ha m
  rw [ih, beta_moment ha, beta_moment ha] at h
  have hpos := ha.pos
  rw [show poch a (m+1) = poch a m * ((a+m)/(1+(m:ℝ))) from
    prod_range_succ (fun i => (a+i)/(1+(i:ℝ))) m] at h
  rw [poch, prod_range_succ, ← poch, harm, sum_range_succ, ← harm]
  field_simp at h ⊢
  linear_combination h

theorem beta_law (ha : Inside a) :
    ProfileLaw [a] (betaProfile a) (betaMean a) := by
  refine ⟨beta_profile ha, beta_integrable ha, beta_log_integrable ha, fun m => ?_, fun m => ?_⟩
  · simp [prodAt, beta_moment ha]
  simp [prodAt, sumAt, beta_log_moment ha]

/-- A nonempty list, with repetitions allowed and no pairing hypothesis. -/
structure UnitParams (s : List ℝ) : Prop where
  ne : s ≠ []
  inside : ∀ a ∈ s, Inside a

def fullProfile : List ℝ → ℝ → ℝ
  | [] => 0
  | [a] => betaProfile a
  | a :: b :: s => combine (betaProfile a) (fullProfile (b :: s))

def listMean (s : List ℝ) := (s.map betaMean).sum

variable {s : List ℝ}

theorem UnitParams.law (hs : UnitParams s) : ProfileLaw s (fullProfile s) (listMean s) := by
  induction s with
  | nil => exact (hs.ne rfl).elim
  | cons a s ih =>
  have ha := hs.inside a List.mem_cons_self
  cases s with
  | nil => simpa [fullProfile, listMean] using beta_law ha
  | cons b s =>
  have ht : UnitParams (b::s) :=
    ⟨List.cons_ne_nil _ _, fun x hx => hs.inside x (List.mem_cons_of_mem _ hx)⟩
  exact (beta_law ha).cons (ih ht)

/-- Sufficiency in the sharp power range, for arbitrary real parameters in (0,1). -/
theorem UnitParams.hausdorff (hs : UnitParams s) {τ : ℝ} (hτ : τ ∈ Set.Icc (0:ℝ) 1) :
    Hausdorff (powerMap s τ) :=
  hs.law.hausdorff hτ

end MirrorPeriods.Moments
