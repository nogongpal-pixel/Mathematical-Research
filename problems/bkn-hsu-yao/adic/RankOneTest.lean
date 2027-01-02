/-
Model ID: GPT-6 (exact ID unavailable)
The one-dimensional split torus over Q₅. A compactly supported test
on the affine line forces a specific linear factor in every twisted
inclusion. No meromorphic continuation beyond the initial region is used.
-/
import MinimalLevi
import PolyRoots

noncomputable section
open MeasureTheory Metric TopologicalSpace Filter Topology
namespace BKN.Five.Line

local instance : MeasurableSpace Fˣ := borel Fˣ
local instance : BorelSpace Fˣ := ⟨rfl⟩

def U : Set Fˣ := {z | ‖(z:F)‖ = 1}
theorem mem : (1:Fˣ) ∈ U := by simp [U]
theorem compact : IsCompact U :=
  have im : Prod.fst '' {g | K g} = U :=
    Set.ext fun z => ⟨fun ⟨_,h,e⟩ => e ▸ h.left, fun e => ⟨(z,1,1),⟨e,kOne.right⟩,rfl⟩⟩
  im ▸ kCompact.image continuous_fst

theorem opened : IsOpen U :=
  have pre : (fun z : Fˣ => (z,(1:SL),(1:SL))) ⁻¹' {g | K g} = U :=
    Set.ext fun _ => ⟨fun h => h.1,fun e => ⟨e,kOne.2⟩⟩
  pre ▸ kOpen.preimage (continuous_id.prodMk continuous_const)

def window : PositiveCompacts Fˣ :=
  ⟨⟨U,compact⟩,show (interior U).Nonempty from ⟨1,opened.interior_eq.symm ▸ mem⟩⟩

abbrev dx := Measure.haarMeasure window
theorem volume : dx U = 1 := Measure.haarMeasure_self (K₀ := window)


def level (z : Fˣ) := (z:F).valuation
theorem mul (z w : Fˣ) : level (z*w) = level z + level w :=
  Padic.valuation_mul z.ne_zero w.ne_zero

theorem prime : level uniformizer = 1 := by
  simpa only [Nat.cast_ofNat] using (Padic.valuation_p (p := 5))

theorem down (z : Fˣ) : level (uniformizer⁻¹ * z) = level z - 1 := by
  have h := mul uniformizer (uniformizer⁻¹ * z)
  rw [mul_inv_cancel_left,prime] at h
  omega


theorem valuation (z : Fˣ) : ‖(z:F)‖ = (5:ℝ) ^ (-level z) := by
  simpa only [Nat.cast_ofNat] using Padic.norm_eq_zpow_neg_valuation z.ne_zero

theorem units (z : Fˣ) : z ∈ U ↔ level z = 0 :=
  ⟨fun h => (zdegree z).symm.trans (unitDegree z h),fun h => (valuation z).trans
    ((congrArg ((5:ℝ) ^ ·) (show -level z = 0 by rw [h,neg_zero])).trans (zpow_zero _))⟩

def ball : Set F := closedBall 0 1
theorem ball_mem (z : Fˣ) : (z:F) ∈ ball ↔ 0 ≤ level z := by
  rw [ball,mem_closedBall,dist_zero_right,valuation, zpow_le_one_iff_right₀ (by norm_num : (1:ℝ) < 5), neg_nonpos]

def disc : F → ℂ := ball.indicator 1

theorem disc_cc : HasCompactSupport disc :=
  HasCompactSupport.intro (isCompact_closedBall (0:F) 1) fun _ h => Set.indicator_of_notMem h _


theorem disc_lc : IsLocallyConstant disc := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun z => ?_
  by_cases h : z ∈ ball
  · have hp : IsOpen ball := IsUltrametricDist.isOpen_closedBall _ one_ne_zero
    filter_upwards [hp.mem_nhds h] with w hw
    exact (Set.indicator_of_mem hw (1 : F → ℂ)).trans (Set.indicator_of_mem h (1 : F → ℂ)).symm
  have hc : IsOpen (ballᶜ) := isClosed_closedBall.isOpen_compl
  filter_upwards [hc.mem_nhds h] with w hw
  exact (Set.indicator_of_notMem (show w ∉ ball from hw) (1 : F → ℂ)).trans (Set.indicator_of_notMem h (1 : F → ℂ)).symm

def infl (θ : UnitDatum) : Character := θ.comp (MonoidHom.fst _ _)
def smooth (θ : UnitDatum) := ∀ᶠ z in 𝓝 (1:Fˣ), θ z = 1
def cancel (θ : UnitDatum) := inducing (infl θ)

theorem allowed {θ : UnitDatum} (h : smooth θ) : AllowedDatum (cancel θ) :=
  datum_valid (χ := infl θ) ((continuous_fst.tendsto (1:G)).eventually h) (inducing_apply _)

def act (θ : UnitDatum) (f : Fˣ → ℂ) (z : Fˣ) := (θ z:ℂ) * f z
def restriction (g : F → ℂ) (z : Fˣ) := g z
def input (θ : UnitDatum) := act θ (restriction disc)

theorem auto {θ : UnitDatum} (h : IsLocallyConstant (input θ)) : smooth θ := by
  have u := (IsLocallyConstant.iff_eventually_eq _).mp h 1
  have ev := (Units.continuous_val.tendsto (1:Fˣ)).eventually ((IsLocallyConstant.iff_eventually_eq _).mp disc_lc ((1:Fˣ) : F))
  filter_upwards [u,ev] with z hz hv
  apply Units.ext
  have he : disc ((1:Fˣ) : F) = 1 := Set.indicator_of_mem (by simp [ball]) (1 : F → ℂ)
  change disc (z:F) = disc ((1:Fˣ):F) at hv
  simpa only [input,act,restriction,hv,he,mul_one,map_one] using hz


def integrand (f : Fˣ → ℂ) (ω : UnitDatum) (X : ℂ) (z : Fˣ) :=
  f z * (ω z : ℂ) * X ^ level z

def geo (b : ℂ) (z : Fˣ) := if 0 ≤ level z then b ^ level z else 0

theorem geometric (θ : UnitDatum) (X : ℂ) :
    integrand (input θ) (cancel θ) X = geo ((θ uniformizer : ℂ) * X) := by
  funext z
  rw [integrand,input,cancel,act,restriction,disc,inducing_apply,unitPart,zdegree,geo]
  by_cases h : 0 ≤ level z
  · rw [if_pos h, Set.indicator_of_mem ((ball_mem z).mpr h), Pi.one_apply, mul_one]
    change (θ z:ℂ) * (↑((θ z / θ uniformizer ^ level z)⁻¹) : ℂ) * X ^ level z = _
    rw [inv_div,Units.val_div_eq_div_val,Units.val_zpow_eq_zpow_val, mul_div_cancel₀ _ (θ z).ne_zero,mul_zpow]
  rw [if_neg h,Set.indicator_of_notMem (mt (ball_mem z).mp h),mul_zero,zero_mul,zero_mul]

theorem difference (b : ℂ) (hb : b ≠ 0) (z : Fˣ) :
    geo b z - b * geo b (uniformizer⁻¹ * z) = U.indicator (1 : Fˣ → ℂ) z := by
  rw [geo,geo,down]
  rcases lt_trichotomy (level z) 0 with h|h|h
  · rw [if_neg (not_le.mpr h),if_neg (by omega : ¬0 ≤ level z - 1),mul_zero,sub_zero,Set.indicator_of_notMem (mt (units z).mp h.ne)]
  · rw [Set.indicator_of_mem ((units z).mpr h),h]
    simp
  rw [if_pos h.le, if_pos (by omega : 0 ≤ level z - 1), Set.indicator_of_notMem (mt (units z).mp h.ne')]
  exact sub_eq_zero.mpr (by simpa only [show (1:ℤ) + (level z - 1) = level z by omega, zpow_one] using zpow_add₀ hb 1 (level z - 1))

theorem pole {b : ℂ} (hb : b ≠ 0) (h : Integrable (geo b) dx) :
    (1 - b) * (∫ z, geo b z ∂dx) = 1 := by
  have e := integral_sub h ((h.comp_mul_left uniformizer⁻¹).const_mul b)
  simp only [difference b hb, integral_const_mul, integral_mul_left_eq_self] at e
  rw [integral_indicator opened.measurableSet] at e
  change (∫ _ in U, (1 : ℂ) ∂dx) = _ at e
  rw [setIntegral_const, Measure.real,volume,ENNReal.toReal_one,one_smul] at e
  rw [sub_mul,one_mul,e]

abbrev Inverses := UnitDatum → Polynomial ℂ

/-- Laurent-regular on the domain of absolute convergence, tested on
one representative of each unramified family. -/
def Reg (D : Inverses) (f : Fˣ → ℂ) : Prop :=
  ∀ ω, AllowedDatum ω → ∃ (N : ℕ) (P : Polynomial ℂ), ∀ᶠ x : ℂ in 𝓝[≠] 0,
    Integrable (integrand f ω x) dx ∧
    x ^ N * (D ω).eval x * (∫ z, integrand f ω x z ∂dx) = P.eval x

theorem agree (p q : Polynomial ℂ) (h : ∀ᶠ x : ℂ in 𝓝[≠] 0, p.eval x = q.eval x) :
    p = q := by
  have he := eventually_nhdsWithin_iff.mp h
  apply Polynomial.eq_of_infinite_eval_eq
  refine Set.Infinite.mono ?_ ((infinite_of_mem_nhds (0:ℂ) he).diff (Set.finite_singleton 0))
  exact fun _ e => e.1 e.2

open Polynomial in
theorem obstruction {D : Inverses} {θ : UnitDatum}
    (hf : IsLocallyConstant (input θ)) (hr : Reg D (input θ)) :
    (D (cancel θ)).eval (θ uniformizer:ℂ)⁻¹ = 0 := by
  let a := (θ uniformizer:ℂ)
  have ha : a ≠ 0 := (θ uniformizer).ne_zero
  obtain ⟨N,P,hP⟩ := hr (cancel θ) (allowed (auto hf))
  have eq : (1 - C a * X) * P = X ^ N * D (cancel θ) := by
    apply agree
    filter_upwards [hP, self_mem_nhdsWithin] with x hx hn
    obtain ⟨hi,he⟩ := hx
    rw [geometric] at hi he
    have hp := pole (mul_ne_zero ha (Set.mem_compl_singleton_iff.mp hn)) hi
    rw [eval_mul,eval_sub,eval_one,eval_mul,eval_C,eval_X,eval_mul,eval_pow,eval_X,← he]
    rw [mul_left_comm, hp, mul_one]
  have hev := congrArg (Polynomial.eval a⁻¹) eq
  rw [eval_mul,eval_sub,eval_one,eval_mul,eval_C,eval_X,mul_inv_cancel₀ ha,sub_self,zero_mul,eval_mul,eval_pow,eval_X] at hev
  exact (mul_eq_zero.mp hev.symm).resolve_left (pow_ne_zero _ (inv_ne_zero ha))

def TwistInclusion (S : Set (Fˣ → ℂ)) (θ : UnitDatum) : Prop :=
  ∀ g : F → ℂ, IsLocallyConstant g → HasCompactSupport g →
    act θ (restriction g) ∈ S

theorem no_twist {D : Inverses} (hD : ∀ ω, D ω = 1)
    {S : Set (Fˣ → ℂ)} (hS : ∀ f ∈ S, IsLocallyConstant f ∧ Reg D f) :
    ¬∃ θ, TwistInclusion S θ := by
  rintro ⟨θ,hθ⟩
  obtain ⟨hf,hr⟩ := hS (input θ) (hθ disc disc_lc disc_cc)
  have he := obstruction hf hr
  rw [hD,Polynomial.eval_one] at he
  exact one_ne_zero he

end BKN.Five.Line
#print axioms BKN.Five.Line.disc_lc
#print axioms BKN.Five.Line.disc_cc
#print axioms BKN.Five.Line.obstruction
#print axioms BKN.Five.Line.no_twist
