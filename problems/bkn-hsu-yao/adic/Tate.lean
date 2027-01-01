/-
Model ID: GPT-6 (exact ID unavailable)
Eight rank-one Tate factors for the weights of Sym² and Sym⁴.
The inverse central unit character is a smooth unitary inducing datum.
-/
import NormalModel
noncomputable section
namespace BKN.Five
open Filter Topology

def SmoothTwist (χ : Character) := ∀ᶠ g in 𝓝 (1:G), χ g = 1

lemma kPower {k : G} (h : K k) : ∀ n : ℕ, K (k ^ n)
  | 0 => by rw [pow_zero]; exact kOne
  | n+1 => by rw [pow_succ]; exact kMul (kPower h n) h

lemma kUnitary (χ : Character) (hs : SmoothTwist χ) {k : G} (h : K k) :
    ‖(χ k:ℂ)‖ = 1 := by
  have hc : Continuous fun g => (χ g:ℂ) := by
    apply continuous_iff_continuousAt.mpr
    intro g
    have ht : Tendsto (fun x => g⁻¹*x) (𝓝 g) (𝓝 1) := by
      simpa only [inv_mul_cancel] using (continuous_const.mul continuous_id :
        Continuous (fun x => g⁻¹*x)).tendsto g
    apply (continuousAt_const (y := (χ g:ℂ))).congr_of_eventuallyEq
    filter_upwards [ht.eventually hs] with x hx
    rw [← mul_inv_cancel_left g x, map_mul, hx, mul_one]
  obtain ⟨C,hC⟩ := kCompact.exists_bound_of_continuousOn hc.continuousOn
  have le (x : G) (hx : K x) : ‖(χ x:ℂ)‖ ≤ 1 := by
    by_contra! hlt
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt C hlt
    have b := hC _ (kPower hx n)
    rw [map_pow, Units.val_pow_eq_pow_val, norm_pow] at b
    exact hn.not_ge b
  have hl := le _ (kInv _ h)
  rw [map_inv, Units.val_inv_eq_inv_val, norm_inv] at hl
  exact le_antisymm (le _ h)
    ((inv_le_one_iff₀.mp hl).resolve_left (not_le.mpr (norm_pos_iff.mpr (χ k).ne_zero)))

lemma zdegree (z : Fˣ) : degree (z,1,1) = (z:F).valuation := by
  have e : ‖(z:F)‖ = (5:ℝ)^(-(z:F).valuation) := by
    simpa only [Nat.cast_ofNat] using Padic.norm_eq_zpow_neg_valuation z.ne_zero
  change -logFive ‖(z:F)‖ = _
  rw [e,logFive_pow,neg_neg]

lemma unitDegree (z : Fˣ) (h : ‖(z:F)‖ = 1) : degree (z,1,1) = 0 := by
  change -logFive ‖(z:F)‖ = _
  have e := logFive_pow 0
  rw [zpow_zero] at e
  rw [h,e,neg_zero]

lemma centralUnit (z : Fˣ) :
    ‖((z / uniformizer ^ degree (z,1,1):Fˣ):F)‖ = 1 := by
  have e : ‖(z:F)‖ = (5:ℝ)^(-(z:F).valuation) := by
    simpa only [Nat.cast_ofNat] using Padic.norm_eq_zpow_neg_valuation z.ne_zero
  rw [Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val, norm_div, e, zdegree]
  change _ / ‖(5:F)^((z:F).valuation)‖ = _
  have hn : ‖(5:F)^((z:F).valuation)‖ = (5:ℝ)^(-(z:F).valuation) := by
    simpa only [Nat.cast_ofNat] using Padic.norm_p_zpow (p := 5) (z:F).valuation
  rw [hn,div_self (zpow_ne_zero _ (by norm_num : (5:ℝ) ≠ 0))]

lemma unitary_part (χ : Character) (hs : SmoothTwist χ) (z : Fˣ) :
    ‖(↑(unitPart χ (z,1,1)) : ℂ)‖ = 1 := by
  have h : K (z / uniformizer ^ degree (z,1,1),1,1) :=
    ⟨centralUnit z,kOne.2⟩
  have e := kUnitary χ hs h
  rw [factors, map_div, map_zpow] at e
  exact e

abbrev UnitDatum := Fˣ →* ℂˣ
def AllowedDatum (ω : UnitDatum) : Prop :=
  (∀ z, ‖(ω z : ℂ)‖ = 1) ∧ (∀ᶠ z in 𝓝 (1:Fˣ), ω z = 1) ∧ ω uniformizer = 1

def Cancels (χ : Character) (ω : UnitDatum) : Prop :=
  ∀ z : Fˣ, ω z = (unitPart χ (z,1,1))⁻¹

theorem datum_valid {χ : Character} (hs : SmoothTwist χ) {ω : UnitDatum} (h : Cancels χ ω) :
    AllowedDatum ω := by
  refine ⟨fun z => ?_,?_,?_⟩
  · rw [h,Units.val_inv_eq_inv_val,norm_inv,unitary_part χ hs,inv_one]
  · have ht : Tendsto (fun z : Fˣ => (z,(1:SL),(1:SL))) (𝓝 1) (𝓝 (1:G)) :=
      (continuous_id.prodMk continuous_const).tendsto 1
    filter_upwards [ht.eventually hs,ht.eventually (kOpen.eventually_mem kOne)] with z hz hk
    rw [h, unitPart, unitDegree z hk.1, hz, zpow_zero, div_one, inv_one]
  · have hd : degree (uniformizer,1,1) = 1 := by
      rw [zdegree]
      simpa only [Nat.cast_ofNat] using (Padic.valuation_p (p := 5))
    rw [h,unitPart,hd,zpow_one,factors,div_self',inv_one]


/-- Restrict the torus character to u ↦ (u,u^m,u^n). -/
def onWeight (ω : UnitDatum) (X Y Z : ℂ) (m n : ℤ) (u : Fˣ) : ℂ :=
  (ω u : ℂ) * X^(u:F).valuation * Y^((u:F)^m).valuation * Z^((u:F)^n).valuation

open Classical in
def tateInverse (ψ : Fˣ → ℂ) : ℂ :=
  if ∀ u : Fˣ, ‖(u:F)‖ = 1 → ψ u = 1 then 1 - ψ uniformizer else 1

/-- Sym^(2r) on the double cover has exponents 2r - 2j, hence
r-j in the primitive adjoint coordinate, with 0 ≤ j ≤ 2r. -/
def evenWeights (r : ℕ) : List ℤ := (List.range (2*r+1)).map (fun j => (r:ℤ) - j)

def tateProduct (ω : UnitDatum) (X Y Z : ℂ) : ℂ :=
  ((evenWeights 1).map (fun m => tateInverse (onWeight ω X Y Z m 0))).prod *
  ((evenWeights 2).map (fun n => tateInverse (onWeight ω X Y Z 0 n))).prod

lemma weight_unit {χ : Character} {ω : UnitDatum} (h : Cancels χ ω)
    (X Y Z : ℂ) (m n : ℤ) (u : Fˣ) (hu : ‖(u:F)‖ = 1) :
    onWeight ω X Y Z m n u = 1 ↔ central χ u = 1 := by
  have hv := (zdegree u).symm.trans (unitDegree u hu)
  simp only [onWeight, Padic.valuation_zpow, hv, mul_zero, zpow_zero, mul_one, h u,
    unitPart, unitDegree u hu, div_one, factors, Units.val_eq_one, inv_eq_one]

lemma weight_tate {χ : Character} {ω : UnitDatum} (h : Cancels χ ω) (hω : AllowedDatum ω)
    (X Y Z : ℂ) (m n : ℤ) :
    tateInverse (onWeight ω X Y Z m n) =
      @ite ℂ (Unramified χ) (Classical.propDecidable _) (rootFactor X Y Z m n) 1 := by
  classical
  have he : (∀ u : Fˣ, ‖(u:F)‖ = 1 → onWeight ω X Y Z m n u = 1) ↔ Unramified χ :=
    ⟨fun h₁ u hu => (weight_unit h X Y Z m n u hu).mp (h₁ u hu),
     fun h₂ u hu => (weight_unit h X Y Z m n u hu).mpr (h₂ u hu)⟩
  have hv : (uniformizer:F).valuation = 1 := by
    simpa only [Nat.cast_ofNat] using (Padic.valuation_p (p := 5))
  simp only [tateInverse, he]
  simp only [onWeight, Padic.valuation_zpow, hv, mul_one, zpow_one,
    hω.2.2, Units.val_one, one_mul, rootFactor]

theorem tate_eq {χ : Character} {ω : UnitDatum} (h : Cancels χ ω) (hω : AllowedDatum ω)
    (X Y Z : ℂ) : tateProduct ω X Y Z = torusInverse χ X Y Z := by
  classical
  have h₂ : evenWeights 1 = [1,0,-1] := by decide
  have h₄ : evenWeights 2 = [2,1,0,-1,-2] := by decide
  by_cases hu : Unramified χ
  · simp only [tateProduct, h₂, h₄, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, weight_tate h hω, if_pos hu, mul_one, torusInverse, inverseL]
    ac_rfl
  · simp only [tateProduct, h₂, h₄, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, weight_tate h hω, if_neg hu, mul_one, torusInverse]

end BKN.Five
#print axioms BKN.Five.datum_valid
#print axioms BKN.Five.tate_eq
