import LadderBox.WeightedIntegral

/-! The final transformations t₀ = x τ, u = τ/A and v = τ/B. -/
noncomputable section
namespace LadderBox.Ordered
open MeasureTheory Matrix Finset Filter Topology
open scoped Matrix ENNReal

variable {n : ℕ} {x : ℝ}

def rising (n : ℕ) : Set (P n) := {p | (StrictMono p.1 ∧ ∀ i, 0 < p.1 i) ∧
  (StrictMono p.2.1 ∧ ∀ i, 0 < p.2.1 i) ∧ (∀ i, 0 < p.2.2.1 i) ∧ 0 < p.2.2.2}

theorem rising_open (n : ℕ) : IsOpen (rising n) := by
  have hm {f : P n → V n} (hf : Continuous f) {p : P n}
      (h : StrictMono (f p)) : ∀ᶠ q in 𝓝 p, StrictMono (f q) := by
    simp only [Fin.strictMono_iff_lt_succ]
    apply eventually_all.mpr
    intro i
    have ha : ContinuousAt (fun q => f q i.castSucc) p := by fun_prop
    have hb : ContinuousAt (fun q => f q i.succ) p := by fun_prop
    exact ha.eventually_lt hb (h (Nat.lt_succ_self i.val))
  have hv {f : P n → V n} (hf : Continuous f) {p : P n}
      (h : ∀ i, 0 < f p i) : ∀ᶠ q in 𝓝 p, ∀ i, 0 < f q i := by
    apply eventually_all.mpr
    intro i
    have ha : ContinuousAt (fun q => f q i) p := by fun_prop
    exact continuousAt_const.eventually_lt ha (h i)
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have ht : ∀ᶠ q : P n in 𝓝 p, 0 < q.2.2.2 := by
    have hg : ContinuousAt (fun q : P n => q.2.2.2) p := by fun_prop
    exact continuousAt_const.eventually_lt hg hp.2.2.2
  exact ((hm continuous_fst hp.1.1).and (hv continuous_fst hp.1.2)).and
    (((hm continuous_snd.fst hp.2.1.1).and (hv continuous_snd.fst hp.2.1.2)).and
      ((hv continuous_snd.snd.fst hp.2.2.1).and ht))

def flip (t : ℝ) (v : V n) : V n := fun i => t / v i

def rescale (x : ℝ) (p : P n) : P n :=
  (flip (p.2.2.2 / x) p.1, flip (p.2.2.2 / x) p.2.1, p.2.2.1, p.2.2.2 / x)

def scale (x : ℝ) (p : P n) : P n :=
  (flip p.2.2.2 p.1, flip p.2.2.2 p.2.1, p.2.2.1, x * p.2.2.2)

theorem flip_flip {t : ℝ} (ht : 0 < t) (v : V n) : flip t (flip t v) = v := by
  funext i
  rw [flip, flip, div_div_eq_mul_div, mul_div_cancel_left₀ _ ht.ne']

theorem rescale_maps (hx : 0 < x) : Set.MapsTo (rescale x) (rising n) (region n) := by
  intro p hp
  have ht := div_pos hp.2.2.2 hx
  exact ⟨⟨fun i j h => div_lt_div_of_pos_left ht (hp.1.2 i) (hp.1.1 h),
    fun i => div_pos ht (hp.1.2 i)⟩,
    ⟨fun i j h => div_lt_div_of_pos_left ht (hp.2.1.2 i) (hp.2.1.1 h),
    fun i => div_pos ht (hp.2.1.2 i)⟩,hp.2.2.1,ht⟩

theorem rescale_bij (n : ℕ) (hx : 0 < x) :
    Set.BijOn (rescale x) (rising n) (region n) := by
  have hleft : Set.LeftInvOn (scale x) (rescale x) (rising n) := by
    intro p hp
    simp only [scale,rescale,flip_flip (div_pos hp.2.2.2 hx),mul_div_cancel₀ _ hx.ne']
  refine ⟨rescale_maps hx,hleft.injOn,?_⟩
  intro p hp
  have ht := hp.2.2.2
  refine ⟨scale x p, ?_, ?_⟩
  · exact ⟨⟨fun i j h => div_lt_div_of_pos_left ht (hp.1.2 j) (hp.1.1 h),
      fun i => div_pos ht (hp.1.2 i)⟩,
      ⟨fun i j h => div_lt_div_of_pos_left ht (hp.2.1.2 j) (hp.2.1.1 h),
      fun i => div_pos ht (hp.2.1.2 i)⟩,hp.2.2.1,mul_pos hx ht⟩
  · simp only [scale,rescale,mul_div_cancel_left₀ _ hx.ne',flip_flip ht]

theorem rescale_diff {p : P n} (hp : p ∈ rising n) :
    DifferentiableAt ℝ (rescale x) p := by
  unfold rescale
  apply DifferentiableAt.prodMk
  · apply differentiableAt_pi.mpr
    intro i
    unfold flip
    fun_prop (disch := exact (hp.1.2 i).ne')
  apply DifferentiableAt.prodMk
  · apply differentiableAt_pi.mpr
    intro i
    unfold flip
    fun_prop (disch := exact (hp.2.1.2 i).ne')
  · fun_prop

theorem jac_pair {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    {f : X × Y → X} {g : Y → Y} {a : X} {b : Y}
    (hf : DifferentiableAt ℝ f (a,b)) (hg : DifferentiableAt ℝ g b) :
    jac (fun p => (f p, g p.2)) (a,b) = jac g b * jac (fun u => f (u,b)) a := by
  have hu : DifferentiableAt ℝ (fun p => (f p,p.2)) (a,b) := hf.prodMk differentiableAt_snd
  have hv : DifferentiableAt ℝ (fun p : X × Y => g p.2) (f (a,b),b) :=
    hg.comp (f := Prod.snd) _ differentiableAt_snd
  have hw := differentiableAt_fst.prodMk hv
  exact (jac_comp hu hw).trans (congrArg₂ (· * ·) (jac_lower hv) (jac_upper hf))

theorem flip_deriv {v : V n} {t : ℝ} (hv : ∀ i, 0 < v i) :
    HasFDerivAt (flip t) (op (-diagonal fun i => t / (v i ^ 2))) v := by
  apply hasFDerivAt_pi'.mpr
  intro i
  have hi := (hasDerivAt_inv (hv i).ne').comp_hasFDerivAt v (hasFDerivAt_apply (𝕜 := ℝ) i v)
  simp only [flip, div_eq_mul_inv]
  convert hi.const_mul t using 1
  ext z
  simp [mulVec_diagonal, mul_assoc]

theorem flip_jac {v : V n} {t : ℝ} (ht : 0 < t) (hv : ∀ i, 0 < v i) :
    |jac (flip t) v| = ∏ i, t / (v i ^ 2) := by
  rw [jac, (flip_deriv hv).fderiv, op_det, det_neg, det_diagonal, abs_mul, abs_pow,
    abs_neg, abs_one, one_pow, one_mul, abs_of_pos]
  exact prod_pos fun i _ => div_pos ht (pow_pos (hv i) _)

theorem rescale_jac (hx : 0 < x) {p : P n} (hp : p ∈ rising n) :
    |jac (rescale x) p| = x⁻¹ * (∏ i, (p.2.2.2 / x) / p.2.1 i ^ 2) *
      (∏ i, (p.2.2.2 / x) / p.1 i ^ 2) := by
  let f := fun q : P n => (rescale x q).1
  let g := fun z : V n × V n × ℝ => (rescale x (p.1,z)).2
  let k := fun z : V n × ℝ => (z.1,z.2 / x)
  have hf := rescale_diff (x := x) hp
  have hg : DifferentiableAt ℝ g p.2 :=
    hf.snd.comp (f := fun v => (p.1,v)) p.2 (by fun_prop)
  have hk : DifferentiableAt ℝ k p.2.2 := by unfold k; fun_prop
  have h1 : jac (rescale x) p = jac g p.2 * jac (flip (p.2.2.2 / x)) p.1 :=
    jac_pair (a := p.1) (b := p.2) (f := f) hf.fst hg
  have h2 : jac g p.2 = jac k p.2.2 * jac (flip (p.2.2.2 / x)) p.2.1 :=
    jac_pair (a := p.2.1) (b := p.2.2) (f := fun q => (g q).1) hg.fst hk
  have h3 : jac k p.2.2 = jac (fun t => t / x) p.2.2.2 :=
    jac_lower (x := p.2.2.1) (y := p.2.2.2) (f := fun q => (k q).2) hk.snd
  have ht := div_pos hp.2.2.2 hx
  rw [h1,h2,h3,scalar_jac,abs_mul,abs_mul,abs_of_pos (inv_pos.mpr hx),
    flip_jac ht hp.1.2,flip_jac ht hp.2.1.2]

def H (x : ℝ) (p : P n) (i : Fin (n+1)) : ℝ :=
  p.2.2.2 / x + ∑ k : Fin (n+1) with k ≤ i, p.2.2.1 k * (p.1 k + p.2.1 k + p.1 k * p.2.1 k)

theorem H_eq (hx : 0 < x) {p : P n} (hp : p ∈ rising n) (i) :
    H x p i = p.2.2.2 / x * R (rescale x p) i := by
  simp only [H, R, rescale, flip, mul_add, mul_one, Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro k _
  have ht := (div_pos hp.2.2.2 hx).ne'
  have hu := (hp.1.2 k).ne'
  have hv := (hp.2.1.2 k).ne'
  generalize p.2.2.2 / x = t at *
  field_simp

def finalDensity (x q : ℝ) (p : P n) : ℝ :=
  x⁻¹ * Real.exp (-p.2.2.2 - ∑ i, p.2.2.1 i) *
    ∏ i, ((p.2.2.1 i * p.1 i * p.2.1 i / H x p i ^ 2) ^ q * (p.1 i * p.2.1 i)⁻¹)

theorem rescale_density (hx : 0 < x) (q : ℝ) {p : P n} (hp : p ∈ rising n) :
    |jac (rescale x) p| * weightedDensity x q (rescale x p) = finalDensity x q p := by
  let t := p.2.2.2 / x
  have ht : 0 < t := div_pos hp.2.2.2 hx
  have hu (i) := (hp.1.2 i).ne'
  have hv (i) := (hp.2.1.2 i).ne'
  have hn := ht.ne'
  have he (i) :
      p.2.2.1 i / (t / p.1 i * (t / p.2.1 i) * R (rescale x p) i ^ 2) =
      p.2.2.1 i * p.1 i * p.2.1 i / H x p i ^ 2 := by
    rw [H_eq hx hp]
    change _ = _ / (t * R (rescale x p) i) ^ 2
    have ha := hu i
    have hb := hv i
    by_cases hz : R (rescale x p) i = 0
    · simp [hz]
    field_simp
  have hf (i) :
      (t / p.2.1 i ^ 2) * (t / p.1 i ^ 2) * (t / p.1 i * (t / p.2.1 i))⁻¹ =
      (p.1 i * p.2.1 i)⁻¹ := by
    have ha := hu i
    have hb := hv i
    field_simp
  rw [rescale_jac hx hp]
  change x⁻¹ * (∏ i, t / p.2.1 i ^ 2) * (∏ i, t / p.1 i ^ 2) *
    (Real.exp (-x * t - ∑ i, p.2.2.1 i) *
      ∏ i, ((p.2.2.1 i / (t / p.1 i * (t / p.2.1 i) * R (rescale x p) i ^ 2)) ^ q *
        (t / p.1 i * (t / p.2.1 i))⁻¹)) = _
  have hxt : -x * t = -p.2.2.2 := by rw [neg_mul, show x * t = _ from mul_div_cancel₀ _ hx.ne']
  simp only [hxt, finalDensity, he, ← hf, prod_mul_distrib]
  ac_rfl

/-- The ordered integral of (2), with x⁻¹ inside the density. -/
theorem schwinger_ordered (n : ℕ) (hx : 0 < x) (q : ℝ) :
    Transport (positive n) (rising n) (schwinger x q) (finalDensity x q) := by
  exact (schwinger_weighted n x q).trans
    (transport_of_jac (rising_open n).measurableSet (rescale_bij n hx)
      (fun _ => rescale_diff) (fun _ => rescale_density hx q))

end LadderBox.Ordered
