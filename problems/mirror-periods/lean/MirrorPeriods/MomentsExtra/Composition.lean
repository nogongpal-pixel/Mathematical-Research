module

public import MirrorPeriods.MomentsExtra.Logistic

/-!
# The profile of a product and the two moment recursions
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Moments

open Finset PowerSeries Filter
open scoped Topology
open MeasureTheory


def slice (f g : ℝ → ℝ) (w z : ℝ) := f (logX w z) * g (logY w z)

def combine (f g : ℝ → ℝ) (w : ℝ) := ∫ z, slice f g w z

variable {f g : ℝ → ℝ}

theorem Profile.slice_pos (hf : Profile f) (hg : Profile g) (w z : ℝ) :
    0 < slice f g w z := mul_pos (hf.pos _) (hg.pos _)

theorem Profile.slice_cont (hf : Profile f) (hg : Profile g) (w : ℝ) :
    Continuous (slice f g w) := by
  refine (hf.cont.comp ?_).mul (hg.cont.comp ?_)
  · exact continuous_const.sub (softplus_continuous.comp continuous_neg)
  exact continuous_const.sub
    (softplus_continuous.comp (continuous_id.add continuous_const))

theorem Profile.slice_mono (hf : Profile f) (hg : Profile g) (z : ℝ) :
    Monotone fun w => slice f g w z :=
  fun _ _ h => mul_le_mul (hf.mono (logX_mono z h)) (hg.mono (logY_mono z h))
    (hg.pos _).le (hf.pos _).le

theorem Profile.slice_mid (hf : Profile f) (hg : Profile g) (w u z t : ℝ) :
    slice f g w z * slice f g u t ≤ slice f g ((w+u)/2) ((z+t)/2)^2 := by
  rw [slice, slice, slice, mul_pow, mul_mul_mul_comm]
  exact mul_le_mul
    ((hf.mid _ _).trans
      (pow_le_pow_left₀ (hf.pos _).le (hf.mono (logX_mid w u z t)) _))
    ((hg.mid _ _).trans
      (pow_le_pow_left₀ (hg.pos _).le (hg.mono (logY_mid w u z t)) _))
    (mul_nonneg (hg.pos _).le (hg.pos _).le) (sq_nonneg _)

theorem term_slice (f g : ℝ → ℝ) (m : ℕ) (w z : ℝ) :
    termProfile f m (logX w z) * termProfile g m (logY w z) =
      slice f g w z * (logistic w * logistic w ^ m) := by
  unfold termProfile slice
  rw [logistic_mul w z, mul_pow]
  ring

theorem Profile.slice_density (hf : Profile f) (hg : Profile g)
    (hi : Integrable (termProfile f 0)) (hj : Integrable (termProfile g 0)) (w : ℝ) :
    Density (slice f g w) := by
  refine ⟨hf.slice_pos hg w, hf.slice_cont hg w, ?_⟩
  have hp := hi.mul_prod hj
  have h := ((preserving_foldLog.integrable_comp hp.aestronglyMeasurable).mpr hp).prod_right_ae
  have hu : ∃ᵐ u : ℝ, u ∈ Set.Ioi w := frequently_ae_mem_iff.mpr
    (isOpen_Ioi.measure_pos volume Set.nonempty_Ioi).ne'
  obtain ⟨u, hwu, hu⟩ := (hu.and_eventually h).exists
  change Integrable (fun z => termProfile f 0 (logX u z) * termProfile g 0 (logY u z)) at hu
  have h0 := hu.mul_const (logistic u)⁻¹
  simp only [term_slice, pow_zero, mul_one, mul_assoc, mul_inv_cancel₀ (logistic_inside u).pos.ne']
    at h0
  refine h0.mono' (hf.slice_cont hg w).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  exact (Real.norm_of_nonneg (hf.slice_pos hg w z).le).trans_le
    (hf.slice_mono hg z (Set.mem_Ioi.mp hwu).le)

theorem Profile.combined (hf : Profile f) (hg : Profile g)
    (hi : Integrable (termProfile f 0)) (hj : Integrable (termProfile g 0)) :
    Profile (combine f g) := by
  have hd := hf.slice_density hg hi hj
  refine ⟨fun w => (hd w).total_pos, ?_, ?_, fun w u =>
    prekopa_mid (hd w) (hd u) (hd _) (hf.slice_mid hg w u)⟩
  refine continuous_iff_continuousAt.mpr fun w => continuousAt_of_dominated
    (F := slice f g)
    (Eventually.of_forall fun t => (hd t).cont.aestronglyMeasurable) ?_
    (hd (w+1)).int (ae_of_all _ fun z => ?_)
  · filter_upwards [gt_mem_nhds (lt_add_one w)] with t ht
    exact ae_of_all _ fun z => (Real.norm_of_nonneg (hf.slice_pos hg t z).le).trans_le
      (hf.slice_mono hg z ht.le)
  · unfold slice logX logY
    have hfc := hf.cont
    have hgc := hg.cont
    fun_prop
  exact fun a b hab => integral_mono (hd a).int (hd b).int (fun z => hf.slice_mono hg z hab)

def logTerm (f : ℝ → ℝ) (m : ℕ) (x : ℝ) := softplus x * termProfile f m x

theorem term_combined (m : ℕ)
    (hi : Integrable (termProfile f m)) (hj : Integrable (termProfile g m)) :
    Integrable (termProfile (combine f g) m) ∧
    total (termProfile (combine f g) m) =
      total (termProfile f m) * total (termProfile g m) := by
  have h := integral_fold (hi.mul_prod hj)
  simp only [term_slice, integral_prod_mul, integral_mul_const] at h
  unfold termProfile combine
  simpa only [total, termProfile, mul_assoc] using! h

theorem log_slice (f g : ℝ → ℝ) (m : ℕ) (w z : ℝ) :
    logTerm f m (logX w z) * termProfile g m (logY w z) +
      termProfile f m (logX w z) * logTerm g m (logY w z) =
      softplus w * (slice f g w z * (logistic w * logistic w ^ m)) := by
  rw [← term_slice, softplus_add w z, logTerm, logTerm]
  ring

theorem log_combined (m : ℕ) (hi : Integrable (termProfile f m))
    (hj : Integrable (termProfile g m)) (hsi : Integrable (logTerm f m))
    (hsj : Integrable (logTerm g m)) :
    Integrable (logTerm (combine f g) m) ∧
    total (logTerm (combine f g) m) =
      total (logTerm f m) * total (termProfile g m) +
        total (termProfile f m) * total (logTerm g m) := by
  have h := integral_fold ((hsi.mul_prod hj).add (hi.mul_prod hsj))
  simp only [Pi.add_apply, log_slice, integral_const_mul, integral_mul_const,
    integral_add (hsi.mul_prod hj) (hi.mul_prod hsj), integral_prod_mul] at h
  unfold logTerm termProfile combine
  simpa only [total, logTerm, termProfile, mul_assoc] using! h

/-- The normalized moment and differentiated-moment identities, in log coordinates. -/
structure ProfileLaw (s : List ℝ) (g : ℝ → ℝ) (b : ℝ) : Prop extends Profile g where
  int : ∀ m, Integrable (termProfile g m)
  int_log : ∀ m, Integrable (logTerm g m)
  moment : ∀ m, total (termProfile g m) = prodAt poch s m
  log_moment : ∀ m, total (logTerm g m) = prodAt poch s m * (b - sumAt harm s m)

variable {a b c : ℝ} {s : List ℝ}

theorem ProfileLaw.cons (hf : ProfileLaw [a] f b) (hg : ProfileLaw s g c) :
    ProfileLaw (a :: s) (combine f g) (b+c) := by
  have hm (m : ℕ) := term_combined m (hf.int m) (hg.int m)
  have hl (m : ℕ) := log_combined m (hf.int m) (hg.int m) (hf.int_log m) (hg.int_log m)
  refine ⟨hf.combined hg.toProfile (hf.int 0) (hg.int 0), fun m => (hm m).1,
    fun m => (hl m).1, fun m => ?_, fun m => ?_⟩
  · simp [(hm m).2, hf.moment, hg.moment, prodAt]
  simp only [(hl m).2, hf.moment, hg.moment, hf.log_moment, hg.log_moment,
    prodAt_cons, sumAt_cons, show prodAt poch [] = fun _ => 1 from rfl,
    show sumAt harm [] = fun _ => 0 from rfl]
  ring

def powerMap (s : List ℝ) (τ : ℝ) := exponential (C τ * logMap s)

@[simp] theorem powerMap_const (s : List ℝ) (τ : ℝ) :
    constantCoeff (powerMap s τ) = 1 := const_exp _ (by simp)

@[simp] theorem powerMap_one (s : List ℝ) : powerMap s 1 = unitMap s := by
  simp [powerMap, unitMap]

theorem ProfileLaw.series (hg : ProfileLaw s g b) : profileSeries g 1 = period s := by
  refine PowerSeries.ext fun m => ?_
  simpa only [profileSeries, period, coeff_mk, Pi.one_apply, one_mul, total] using! hg.moment m

theorem ProfileLaw.cost (hg : ProfileLaw s g b) (τ : ℝ) :
    profileSeries g (fun x => τ * softplus x) =
      C τ * ((C b - logMap s) * period s) := by
  rw [sub_mul, logMap_mul]
  refine PowerSeries.ext fun m => ?_
  simp only [profileSeries, period, companion, coeff_C_mul, coeff_mk, map_sub, mul_assoc τ,
    integral_const_mul]
  rw [show (∫ x, softplus x * termProfile g m x) = _ from hg.log_moment m]
  ring

theorem ProfileLaw.hausdorff (hg : ProfileLaw s g b) {τ : ℝ} (hτ : τ ∈ Set.Icc (0:ℝ) 1) :
    Hausdorff (powerMap s τ) := by
  have h := hg.full hg.int hg.int_log hτ
  rw [hg.series, hg.cost, centerQuot, mul_assoc (C τ), mul_assoc _ (period s),
    PowerSeries.mul_inv_cancel _ (by simp), mul_one] at h
  simpa [mul_sub, powerMap] using h

end MirrorPeriods.Moments
