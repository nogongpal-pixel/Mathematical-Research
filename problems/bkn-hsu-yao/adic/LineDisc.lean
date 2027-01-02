/-
Model ID: GPT-6 (exact ID unavailable)
The disc zeta integral for all twists and all unit data over Q₅.
The unit matching condition and the exact linear divisibility test.
-/
import LineGrowth

noncomputable section
open MeasureTheory Filter Topology
namespace BKN.Five.Line
local instance : MeasurableSpace Fˣ := borel Fˣ
local instance : BorelSpace Fˣ := ⟨rfl⟩

variable {θ ω : UnitDatum} {D : Inverses} {x : ℂ}


lemma slice_measure (n : ℤ) : dx (slice n) = 1 := by
  have he : slice n = (fun h => uniformizer ^ (-n) * h) ⁻¹' U := by
    ext z
    change level z = n ↔ uniformizer ^ (-n) * z ∈ U
    rw [units,mul,level_prime]
    omega
  rw [he,measure_preimage_mul,volume]

lemma geo_int {b : ℂ} (hb : ‖b‖ < 1) : Integrable (geo b) dx := by
  have lc' : IsLocallyConstant (geo b) := level_lc.comp (fun n : ℤ => if 0 ≤ n then b^n else 0)
  have h (n : ℤ) : (∫ z in slice n, ‖geo b z‖ ∂dx) = if 0 ≤ n then ‖b‖^n else 0 := by
    have e : Set.EqOn (fun z => ‖geo b z‖) (fun _ => if 0 ≤ n then ‖b‖^n else 0) (slice n) := by
      intro z hz
      change ‖geo b z‖ = _
      rw [geo,show level z = n from hz]
      split_ifs
      · exact norm_zpow _ _
      exact norm_zero
    rw [setIntegral_congr_fun (slice_open n).measurableSet e,setIntegral_const,Measure.real,slice_measure,ENNReal.toReal_one,one_smul]
  rw [← integrableOn_univ,← union_slice]
  apply integrableOn_iUnion_of_summable_integral_norm (fun n => lc'.continuous.continuousOn.integrableOn_compact (slice_compact n))
  simp_rw [h]
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · simpa only [Int.natCast_nonneg,if_true,zpow_natCast] using summable_geometric_of_lt_one (norm_nonneg b) hb
  rw [← summable_nat_add_iff 1]
  simp
  simp [show ∀ n : ℕ, ¬(n:ℤ) ≤ -1 from fun n => by omega]
  exact summable_zero

lemma disc_invariant {u : Fˣ} (hu : u ∈ U) (z : Fˣ) :
    restriction disc (u*z) = restriction disc z := by
  simp only [restriction,disc,Set.indicator,ball_mem,mul,(units u).mp hu, zero_add,Pi.one_apply]

lemma input_uniform (hθ : smooth θ) : Uniform (input θ) := by
  filter_upwards [hθ,opened.mem_nhds mem] with u hu he z
  rw [input,act,map_mul,hu,one_mul,disc_invariant he,act]

lemma int_input (hθ : smooth θ) (ho : AllowedDatum ω)
    (hx : ‖(θ uniformizer:ℂ) * x‖ < 1) : Integrable (integrand (input θ) ω x) dx := by
  have hi := geo_int hx
  rw [← geometric θ x] at hi
  have c : IsLocallyConstant (integrand (input θ) ω x) := ((lc (input_uniform hθ)).mul (omega_lc ho)).mul (level_lc.comp (fun n => x^n))
  refine hi.mono c.continuous.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  simp only [integrand,norm_mul,ho.1 z,(allowed hθ).1 z,le_refl]

lemma at_unit {u : Fˣ} (hu : u ∈ U) : cancel θ u = (θ u)⁻¹ := by
  rw [cancel,inducing_apply,unitPart,zdegree,show (u:F).valuation = 0 from (units u).mp hu,zpow_zero,div_one]
  rfl

lemma recenter (ho : AllowedDatum ω) (z : Fˣ) : ω (angular z) = ω z := by
  change ω (z / uniformizer ^ level z) = _
  rw [map_div,map_zpow,ho.2.2,one_zpow,div_one]

lemma match_only (hθ : smooth θ) (ho : AllowedDatum ω)
    (hne : (∫ z, integrand (input θ) ω x z ∂dx) ≠ 0) : ω = cancel θ := by
  apply MonoidHom.ext
  intro z
  let u := angular z
  have hu : u ∈ U := angular_mem z
  rw [← recenter ho z,← recenter (allowed hθ) z,at_unit hu]
  let g := integrand (input θ) ω x
  have e : (fun w => g (u*w)) = fun w => ((θ u:ℂ)*(ω u:ℂ))*g w := by
    funext w
    simp only [g,integrand,input,act,map_mul,Units.val_mul,disc_invariant hu,mul,(units u).mp hu,zero_add]
    ring
  have i := integral_mul_left_eq_self (μ := dx) g u
  rw [e,integral_const_mul] at i
  have h : (θ u:ℂ) * (ω u:ℂ) = 1 := mul_right_cancel₀ hne (i.trans (one_mul _).symm)
  exact eq_inv_of_mul_eq_one_right (Units.ext h)

lemma small (a : ℂ) : ∀ᶠ x : ℂ in 𝓝[≠] 0, ‖a*x‖ < 1 := by
  have h : Tendsto (fun x : ℂ => ‖a*x‖) (𝓝 0) (𝓝 0) := by
    simpa only [id_eq,mul_zero,norm_zero] using ((continuous_const.mul continuous_id : Continuous (fun x => a*x)).norm.tendsto 0)
  exact (tendsto_nhdsWithin_of_tendsto_nhds h).eventually (gt_mem_nhds zero_lt_one)

open Polynomial in
theorem reg_input (hθ : smooth θ) (he : (D (cancel θ)).eval (θ uniformizer:ℂ)⁻¹ = 0) :
    Reg D (input θ) := by
  intro ω ho
  let a := (θ uniformizer:ℂ)
  have ha : a ≠ 0 := (θ uniformizer).ne_zero
  by_cases h : ω = cancel θ
  · subst ω
    obtain ⟨Q,hQ⟩ := (dvd_iff_isRoot (a := a⁻¹) (p := D (cancel θ))).mpr he
    refine ⟨0,C (-a⁻¹) * Q,?_⟩
    filter_upwards [small a,self_mem_nhdsWithin] with x hx hne
    have hi := int_input hθ ho hx
    refine ⟨hi,?_⟩
    have hp := pole (mul_ne_zero ha (Set.mem_compl_singleton_iff.mp hne)) (geo_int hx)
    have eq : x - a⁻¹ = -a⁻¹ * (1 - a*x) := by
      rw [neg_mul, mul_sub,mul_one,← mul_assoc,inv_mul_cancel₀ ha,one_mul,neg_sub]
    rw [pow_zero,one_mul,hQ,eval_mul,eval_sub,eval_X,eval_C,eval_mul,eval_C,eq,geometric]
    change -a⁻¹ * (1-a*x) * Q.eval x * (∫ z, geo (a*x) z ∂dx) = _
    rw [mul_right_comm _ (Q.eval x),mul_assoc (-a⁻¹),hp,mul_one]
  refine ⟨0,0,?_⟩
  filter_upwards [small a] with x hx
  refine ⟨int_input hθ ho hx,?_⟩
  rw [eval_zero, show (∫ z, integrand (input θ) ω x z ∂dx) = 0 from by_contra fun hn => h (match_only hθ ho hn),mul_zero]

theorem disc_test_iff (hd : Nonzero D) :
    Schwartz D (input θ) ↔ smooth θ ∧ (D (cancel θ)).eval (θ uniformizer:ℂ)⁻¹ = 0 :=
  ⟨fun h => ⟨auto h.1, obstruction h.1 h.2.2.1⟩,
   fun h => (schwartz_iff hd).mpr ⟨input_uniform h.1, reg_input h.1 h.2⟩⟩

variable {h : F → ℂ}

lemma compact_lower (hc : HasCompactSupport h) :
    ∃ a : ℤ, ∀ z : Fˣ, level z < a → h z = 0 := by
  obtain ⟨C,hC⟩ := hc.isCompact.exists_bound_of_continuousOn continuous_id.continuousOn
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt C (by norm_num : (1:ℝ) < 5)
  refine ⟨-(m:ℤ),fun z hz => ?_⟩
  by_contra hn
  have h0 : ‖(z:F)‖ ≤ C := hC _ (subset_tsupport _ hn)
  rw [valuation] at h0
  rw [← zpow_natCast] at hm
  exact hm.not_ge ((zpow_right_mono₀ (by norm_num : (1:ℝ) ≤ 5) (by omega : (m:ℤ) ≤ -level z)).trans h0)

lemma restrict_compact (hc : HasCompactSupport h) (hh : IsLocallyConstant h) (h0 : h 0 = 0) :
    HasCompactSupport (restriction h) := by
  obtain ⟨a,ha⟩ := compact_lower hc
  obtain ⟨b,hb⟩ := near_zero hh
  exact bounded_compact a b ha (fun z hz => (hb z hz).trans h0)

lemma theta_lc (hθ : smooth θ) : IsLocallyConstant (fun z => (θ z:ℂ)) := by
  apply lc
  filter_upwards [hθ] with u hu z
  rw [map_mul,hu,one_mul]

/-- One affine test is equivalent to inclusion of every affine test. -/
theorem disc_suffices : TwistInclusion {f | Schwartz D f} θ ↔ Schwartz D (input θ) := by
  refine ⟨fun e => e disc disc_lc disc_cc,fun hs h hh hc => ?_⟩
  let g : F → ℂ := h - Function.const F (h 0) * disc
  have hg : IsLocallyConstant g := hh.sub ((IsLocallyConstant.const _).mul disc_lc)
  have gc : HasCompactSupport g := hc.sub disc_cc.mul_left
  have g0 : g 0 = 0 := by
    have d0 : disc 0 = 1 := Set.indicator_of_mem (by simp [ball]) (1 : F → ℂ)
    simp [g,d0]
  have t : Schwartz D (act θ (restriction g)) := schwartz_compact D ((theta_lc (auto hs.1)).mul (hg.comp_continuous Units.continuous_val)) (restrict_compact gc hg g0).mul_left
  have eq : act θ (restriction h) = fun z => h 0 * input θ z + act θ (restriction g) z := by
    funext z
    simp only [input,act,restriction,g,Pi.sub_apply,Pi.mul_apply,Function.const_apply]
    ring
  rw [eq]
  exact hs.combine t (h 0)

theorem twist_iff (hd : Nonzero D) :
    TwistInclusion {f | Schwartz D f} θ ↔ smooth θ ∧ (D (cancel θ)).eval (θ uniformizer:ℂ)⁻¹ = 0 :=
  disc_suffices.trans (disc_test_iff hd)

def param (ω : UnitDatum) (b : ℂˣ) : UnitDatum where
  toFun z := (ω z * b ^ level z)⁻¹
  map_one' := by simp [show level 1 = 0 from (units _).mp mem]
  map_mul' z w := by
    rw [map_mul, mul, zpow_add, mul_mul_mul_comm, mul_inv]

lemma param_smooth (ho : AllowedDatum ω) (b : ℂˣ) : smooth (param ω b) := by
  filter_upwards [ho.2.1, opened.mem_nhds mem] with z hz hu
  change (ω z * b ^ level z)⁻¹ = 1
  rw [hz,(units _).mp hu,zpow_zero,mul_one,inv_one]

lemma param_cancel (ho : AllowedDatum ω) (b : ℂˣ) : cancel (param ω b) = ω := by
  apply MonoidHom.ext
  intro z
  rw [← recenter (allowed (param_smooth ho b)) z,at_unit (angular_mem z)]
  change ((ω (angular z) * b ^ level (angular z))⁻¹)⁻¹ = ω z
  rw [inv_inv,(units _).mp (angular_mem z),zpow_zero,mul_one,recenter ho]

lemma param_value (ho : AllowedDatum ω) (b : ℂˣ) : (param ω b uniformizer:ℂ)⁻¹ = (b:ℂ) := by
  change (↑((ω uniformizer * b ^ level uniformizer)⁻¹) : ℂ)⁻¹ = _
  rw [ho.2.2,prime,zpow_one,one_mul,Units.val_inv_eq_inv_val,inv_inv]

theorem exists_twist_iff (hd : Nonzero D) :
    (∃ θ, TwistInclusion {f | Schwartz D f} θ) ↔
    ∃ ω, AllowedDatum ω ∧ ∃ b : ℂˣ, (D ω).eval (b:ℂ) = 0 :=
  ⟨fun ⟨θ,h⟩ =>
    let q := (twist_iff hd).mp h
    ⟨cancel θ,allowed q.1,(θ uniformizer)⁻¹, by rw [Units.val_inv_eq_inv_val,q.2]⟩,
   fun ⟨ω,ho,b,h⟩ => ⟨param ω b,(twist_iff hd).mpr ⟨param_smooth ho b, by
     rw [param_cancel ho,param_value ho,h]⟩⟩⟩

open Polynomial in
theorem exists_twist_iff_positive_degree (hd : Nonzero D) :
    (∃ θ, TwistInclusion {f | Schwartz D f} θ) ↔
    ∃ ω, AllowedDatum ω ∧ 0 < (D ω).natDegree := by
  rw [exists_twist_iff hd]
  constructor
  · rintro ⟨ω,ho,b,h⟩
    refine ⟨ω,ho,Nat.pos_of_ne_zero fun he => hd ω ho ?_⟩
    have e := eq_C_of_natDegree_eq_zero he
    rw [e,eval_C] at h ⊢
    exact h
  rintro ⟨ω,ho,h⟩
  have hn : (D ω).degree ≠ 0 := fun e => h.ne' (natDegree_eq_of_degree_eq_some e)
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_root (D ω) hn
  have hne : b ≠ 0 := fun e => hd ω ho (e ▸ hb : (D ω).IsRoot 0)
  exact ⟨ω,ho,Units.mk0 b hne,hb⟩

end BKN.Five.Line
#print axioms BKN.Five.Line.int_input
#print axioms BKN.Five.Line.match_only
#print axioms BKN.Five.Line.disc_test_iff
#print axioms BKN.Five.Line.disc_suffices
#print axioms BKN.Five.Line.twist_iff
#print axioms BKN.Five.Line.exists_twist_iff_positive_degree
