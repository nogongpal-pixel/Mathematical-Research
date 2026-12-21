import LadderBox.OrderedBox
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Ordered logarithmic variables in Section 2. -/
noncomputable section
namespace LadderBox.Ordered
open MeasureTheory Matrix Finset Filter Topology
open scoped Matrix ENNReal
variable {n : ℕ} {q x : ℝ}

/-- Both logarithmic arrays range over all ordered real values. -/
def logRegion (n : ℕ) : Set (P n) := {p | StrictMono p.1 ∧ StrictMono p.2.1 ∧
  (∀ i, 0 < p.2.2.1 i) ∧ 0 < p.2.2.2}

def expList (q : ℝ) (α : V n) : V n := fun i => Real.exp (α i / q)

def logList (q : ℝ) (u : V n) : V n := fun i => q * Real.log (u i)

def fromLogs (q : ℝ) (p : P n) : P n :=
  (expList q p.1, expList q p.2.1, p.2.2)

def toLogs (q : ℝ) (p : P n) : P n :=
  (logList q p.1, logList q p.2.1, p.2.2)

theorem expList_deriv (q : ℝ) (a : V n) :
    HasFDerivAt (expList q) (op (diagonal (fun i => expList q a i / q))) a := by
  apply hasFDerivAt_pi'.mpr
  intro i
  have hd := (hasFDerivAt_apply (𝕜 := ℝ) i a).mul_const q⁻¹
  have he := (Real.hasDerivAt_exp (a i * q⁻¹)).comp_hasFDerivAt a hd
  simp only [expList, div_eq_mul_inv]
  convert he using 1
  ext z
  simp [mulVec_diagonal]
  ring

theorem fromLogs_diff (q : ℝ) (p : P n) : DifferentiableAt ℝ (fromLogs q) p := by
  have ha := (expList_deriv q p.1).differentiableAt
  have hb := (expList_deriv q p.2.1).differentiableAt
  exact (ha.comp (f := Prod.fst) p differentiableAt_fst).prodMk
    ((hb.comp (f := fun v : P n => v.2.1) p (by fun_prop)).prodMk (by fun_prop))

theorem fromLogs_jac (hq : 0 < q) (p : P n) :
    |jac (fromLogs q) p| =
    (∏ i, (expList q p.1 i / q) * (expList q p.2.1 i / q)) := by
  have ha := (expList_deriv q p.1).differentiableAt
  have hb := (expList_deriv q p.2.1).differentiableAt
  have hc : DifferentiableAt ℝ id p.2.2 := differentiableAt_id
  have hd := (HasFDerivAt.prodMap p.2 hb.hasFDerivAt hc.hasFDerivAt).differentiableAt
  change |jac (Prod.map (expList q) (Prod.map (expList q) id)) (p.1,p.2.1,p.2.2)| = _
  rw [jac_prod ha hd,jac_prod hb hc]
  have hi : jac id p.2.2 = 1 := by
    rw [jac,(hasFDerivAt_id _).fderiv]
    exact LinearMap.det_id
  rw [hi,mul_one,jac,jac,(expList_deriv q p.1).fderiv,(expList_deriv q p.2.1).fderiv,
    op_det,op_det,det_diagonal,det_diagonal,← prod_mul_distrib,abs_of_pos]
  exact prod_pos fun i _ => mul_pos (div_pos (Real.exp_pos _) hq) (div_pos (Real.exp_pos _) hq)

theorem fromLogs_maps (hq : 0 < q) : Set.MapsTo (fromLogs q) (logRegion n) (rising n) := by
  intro p hp
  exact ⟨⟨fun _ _ hij => Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (hp.1 hij) hq),
    fun _ => Real.exp_pos _⟩,
    ⟨fun _ _ hij => Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (hp.2.1 hij) hq),
    fun _ => Real.exp_pos _⟩,hp.2.2⟩

theorem fromLogs_bij (n : ℕ) (hq : 0 < q) :
    Set.BijOn (fromLogs q) (logRegion n) (rising n) := by
  have he (p : P n) : toLogs q (fromLogs q p) = p := by
    have hc (v : V n) : logList q (expList q v) = v := by
      funext i
      simp [logList,expList,mul_div_cancel₀ _ hq.ne']
    simp only [toLogs,fromLogs,hc]
  refine ⟨fromLogs_maps hq, (show Function.LeftInverse (toLogs q) (fromLogs q) from he).injective.injOn,?_⟩
  intro p hp
  refine ⟨toLogs q p, ?_, ?_⟩
  · exact ⟨fun i j h => mul_lt_mul_of_pos_left (Real.log_lt_log (hp.1.2 i) (hp.1.1 h)) hq,
      fun i j h => mul_lt_mul_of_pos_left (Real.log_lt_log (hp.2.1.2 i) (hp.2.1.1 h)) hq,
      hp.2.2⟩
  · have hc (v : V n) (hv : ∀ i, 0 < v i) : expList q (logList q v) = v := by
      funext i
      simp [logList,expList,mul_div_cancel_left₀ _ hq.ne',Real.exp_log (hv i)]
    simp only [toLogs,fromLogs,hc _ hp.1.2,hc _ hp.2.1.2]

theorem logRegion_open (n : ℕ) : IsOpen (logRegion n) := by
  have h : (logRegion n) = fromLogs 1 ⁻¹' rising n := by
    ext p
    constructor
    · exact fun hp => fromLogs_maps one_pos hp
    · intro hp
      change fromLogs 1 p ∈ rising n at hp
      have he (v : V n) (hv : StrictMono (expList 1 v)) : StrictMono v := by
        intro i j hij
        simpa [expList] using hv hij
      exact ⟨he p.1 hp.1.1,he p.2.1 hp.2.1.1,hp.2.2⟩
  rw [h]
  exact (rising_open n).preimage (show Differentiable ℝ (fromLogs 1 : P n → P n)
    from fun p => fromLogs_diff 1 p).continuous


/-- H in the ordered logarithmic coordinates. -/
def logH (x q : ℝ) (p : P n) (i : Fin (n+1)) : ℝ :=
  H x (fromLogs q p) i

/-- The logarithmic integrand after removing x⁻¹ and q^(-2(n+1)). -/
def logCore (x q : ℝ) (p : P n) : ℝ :=
  Real.exp (-p.2.2.2 - ∑ i, p.2.2.1 i) *
    ∏ i, (p.2.2.1 i ^ q * Real.exp (p.1 i + p.2.1 i) / ((logH x q p i ^ 2) ^ q))

def logDensity (x q : ℝ) (p : P n) : ℝ :=
  (x⁻¹ * (q ^ (2 * (n+1)))⁻¹) * logCore x q p

theorem log_factor (hq : 0 < q) (a b t z : ℝ) (ht : 0 < t) :
    let u := Real.exp (a / q)
    let v := Real.exp (b / q)
    (u / q * (v / q)) * ((t * u * v / z ^ 2) ^ q * (u * v)⁻¹) =
      (q ^ 2)⁻¹ * (t ^ q * Real.exp (a + b) / ((z ^ 2) ^ q)) := by
  intro u v
  have hu : 0 < u := Real.exp_pos _
  have hv : 0 < v := Real.exp_pos _
  have he : u ^ q * v ^ q = Real.exp (a + b) := by
    unfold u v
    rw [← Real.exp_mul, ← Real.exp_mul, div_mul_cancel₀ _ hq.ne', div_mul_cancel₀ _ hq.ne',
      Real.exp_add]
  rw [Real.div_rpow (mul_pos (mul_pos ht hu) hv).le (sq_nonneg _) q,
    Real.mul_rpow (mul_pos ht hu).le hv.le, Real.mul_rpow ht.le hu.le,
    mul_assoc (t ^ q), he, div_mul_div_comm]
  have hw := (mul_pos hu hv).ne'
  rw [show u * v / (q * q) = (q ^ 2)⁻¹ * (u * v) by rw [pow_two,div_eq_mul_inv,mul_comm]]
  generalize t ^ q * Real.exp (a + b) / ((z ^ 2) ^ q) = f
  rw [mul_assoc, mul_left_comm (u * v), mul_inv_cancel₀ hw, mul_one]

theorem fromLogs_density (x : ℝ) (hq : 0 < q) {p : P n} (hp : p ∈ logRegion n) :
    |jac (fromLogs q) p| * finalDensity x q (fromLogs q p) = logDensity x q p := by
  rw [fromLogs_jac hq]
  let a := fun i => expList q p.1 i / q * (expList q p.2.1 i / q)
  let b := fun i => (p.2.2.1 i * expList q p.1 i * expList q p.2.1 i / logH x q p i ^ 2) ^ q *
    (expList q p.1 i * expList q p.2.1 i)⁻¹
  let f := fun i => p.2.2.1 i ^ q * Real.exp (p.1 i + p.2.1 i) / ((logH x q p i ^ 2) ^ q)
  have hf (i) : a i * b i = (q ^ 2)⁻¹ * f i :=
    log_factor hq _ _ _ _ (hp.2.2.1 i)
  let E := Real.exp (-p.2.2.2 - ∑ i, p.2.2.1 i)
  change (∏ i, a i) * (x⁻¹ * E * ∏ i, b i) = x⁻¹ * (q ^ (2 * (n+1)))⁻¹ * (E * ∏ i, f i)
  rw [mul_left_comm, ← prod_mul_distrib]
  simp only [hf, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, inv_pow, ← pow_mul]
  ac_rfl

theorem schwinger_logs (n : ℕ) (hx : 0 < x) (hq : 0 < q) :
    Transport (positive n) (logRegion n) (schwinger x q) (logDensity x q) :=
  (schwinger_ordered n hx q).trans
    (transport_of_jac (logRegion_open n).measurableSet (fromLogs_bij n hq)
      (fun p _ => fromLogs_diff _ p) (fun _ => fromLogs_density x hq))

theorem box_log (n : ℕ) (hx : 0 < x) (hq : 0 < q) :
    q ^ (2 * (n+1)) * box n x q =
      Real.exp (-((n:ℝ)+1) * Real.eulerMascheroniConstant * q) *
        x ^ (-((n:ℝ)+1) * q) * ∫ p in logRegion n, logCore x q p := by
  rw [box, (schwinger_logs n hx hq).integral,
    show (1 - ((n:ℝ)+1) * q) = -((n:ℝ)+1) * q + 1 by ring, Real.rpow_add_one hx.ne']
  unfold logDensity
  rw [integral_const_mul]
  have hn := hx.ne'
  have hm := hq.ne'
  field_simp

end LadderBox.Ordered
