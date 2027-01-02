/-
Model ID: GPT-6 (exact ID unavailable)
Finite angular quotient of a locally constant unit-finite function.
The common level is deduced from finite dimensionality of translations.
-/
import RankOneTest
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

noncomputable section
open Filter Topology
namespace BKN.Five.Line

theorem finite_detection {X Y : Type} (E : Submodule ℂ (X → ℂ))
    [FiniteDimensional ℂ E] {l : Filter Y} (a : Y → E)
    (h : ∀ x : X, ∀ᶠ z in l, (a z).val x = 0) : ∀ᶠ z in l, a z = 0 := by
  let T : Submodule ℂ (Module.Dual ℂ E) :=
    { carrier := {g | ∀ᶠ z in l, g (a z) = 0}
      zero_mem' := Eventually.of_forall fun _ => rfl
      add_mem' := fun {_ _} hg hk => (hg.and hk).mono fun _ e =>
        (congrArg₂ (· + ·) e.1 e.2).trans (zero_add _)
      smul_mem' := fun c _ hg => hg.mono fun _ e => (congrArg (c • ·) e).trans (smul_zero _) }
  obtain ⟨s,hs,he⟩ := Submodule.fg_def.mp (IsNoetherian.noetherian T)
  have hv : ∀ᶠ z in l, ∀ g ∈ s, g (a z) = 0 := (eventually_all_finite hs).mpr fun _ hg => he.le (Submodule.subset_span hg)
  filter_upwards [hv] with z hz
  let B : Submodule ℂ (Module.Dual ℂ E) := LinearMap.ker (Module.Dual.eval ℂ E (a z))
  have ht : T ≤ B := he ▸ (show Submodule.span ℂ s ≤ B from Submodule.span_le.mpr (fun _ hg => hz _ hg))
  refine Subtype.ext (funext fun x => ?_)
  let p : Module.Dual ℂ E := (LinearMap.proj x).comp E.subtype
  exact ht (show p ∈ T from h x)

def angular : Fˣ →* Fˣ where
  toFun z := z / uniformizer ^ level z
  map_one' := by simp [level]
  map_mul' x y := by rw [mul, zpow_add,mul_div_mul_comm]

lemma angular_mem (z : Fˣ) : angular z ∈ U := by
  change ‖((z / uniformizer ^ level z : Fˣ):F)‖ = 1
  simpa only [zdegree,level] using centralUnit z

theorem angular_id {z : Fˣ} (hz : z ∈ U) : angular z = z :=
  (congrArg (fun n : ℤ => z / uniformizer ^ n) ((units z).mp hz)).trans
    (by simp)

theorem angular_near : ∀ᶠ z in 𝓝 (1:Fˣ), angular z = z :=
  (opened.eventually_mem mem).mono fun _ h => angular_id h

theorem angular_prime : angular uniformizer = 1 := by
  change uniformizer / uniformizer ^ level uniformizer = 1
  rw [prime,zpow_one,div_self']

def UnitFinite (f : Fˣ → ℂ) : Prop :=
  ∃ E : Submodule ℂ (Fˣ → ℂ), FiniteDimensional ℂ E ∧
    ∀ u ∈ U, (fun z => f (u*z)) ∈ E

def Uniform (f : Fˣ → ℂ) := ∀ᶠ u in 𝓝 (1 : Fˣ), ∀ z, f (u*z) = f z

variable {f : Fˣ → ℂ}

theorem uniform (hf : IsLocallyConstant f) (h : UnitFinite f) : Uniform f := by
  obtain ⟨E,hE,hm⟩ := h
  have h0 : f ∈ E := by
    simpa only [one_mul] using hm 1 mem
  let a := fun u => (⟨fun z => f (angular u * z) - f z, E.sub_mem (hm _ (angular_mem u)) h0⟩ : E)
  have ha (z : Fˣ) : ∀ᶠ u in 𝓝 (1:Fˣ), (a u).val z = 0 := by
    have ht : Tendsto (fun u : Fˣ => u * z) (𝓝 1) (𝓝 z) := by simpa only [id_eq,one_mul] using (continuous_id.mul continuous_const : Continuous (fun u : Fˣ => u*z)).tendsto 1
    filter_upwards [angular_near,ht.eventually ((IsLocallyConstant.iff_eventually_eq _).mp hf z)] with u hu hv
    exact sub_eq_zero.mpr ((congrArg (fun r => f (r*z)) hu).trans hv)
  filter_upwards [angular_near, finite_detection E a ha] with u hu hv z
  rw [← hu]
  exact sub_eq_zero.mp (congrArg (fun g : E => g.val z) hv)

def stabilizer (f : Fˣ → ℂ) : Subgroup Fˣ where
  carrier := {u | ∀ z, f (angular u*z) = f z}
  one_mem' := fun _ => by simp
  mul_mem' := fun {u v} hu hv z =>
    (congrArg (fun w => f (w*z)) (map_mul angular u v)).trans
      ((congrArg f (mul_assoc _ _ _)).trans ((hu _).trans (hv z)))
  inv_mem' := fun {u} hu z =>
    (hu (angular u⁻¹*z)).symm.trans (congrArg f (by rw [map_inv,mul_inv_cancel_left]))

abbrev Angles (f : Fˣ → ℂ) := Fˣ ⧸ stabilizer f
def code (f : Fˣ → ℂ) : Fˣ →* Angles f := QuotientGroup.mk' (stabilizer f)

theorem code_cont (h : Uniform f) : IsLocallyConstant (fun u => code f u) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have ht : Tendsto (fun u => u / x) (𝓝 x) (𝓝 1) := by
    simpa only [div_self',id_eq] using (continuous_id.div' continuous_const : Continuous (fun u => u/x)).tendsto x
  filter_upwards [ht.eventually h, ht.eventually angular_near] with u hu hv
  apply QuotientGroup.eq_iff_div_mem.mpr
  exact fun z => (congrArg (fun a => f (a*z)) hv).trans (hu z)

theorem code_uniformizer : code f uniformizer = 1 :=
  (QuotientGroup.eq_one_iff uniformizer).mpr fun z =>
    (congrArg (fun a => f (a*z)) angular_prime).trans (congrArg f (one_mul z))

theorem code_angle (z : Fˣ) : code f (angular z) = code f z := by
  change code f (z / uniformizer ^ level z) = _
  rw [map_div,map_zpow,code_uniformizer, one_zpow,div_one]

theorem finite_angles (h : Uniform f) : Finite (Angles f) := by
  letI : CompactSpace U := isCompact_iff_compactSpace.mp compact
  have lc : IsLocallyConstant (fun u : U => code f u) := (code_cont h).comp_continuous continuous_subtype_val
  apply Set.finite_univ_iff.mp
  refine lc.range_finite.subset ?_
  intro y _
  obtain ⟨z,rfl⟩ := QuotientGroup.mk_surjective y
  exact ⟨⟨angular z,angular_mem z⟩,code_angle z⟩


theorem same_shell {x y : Fˣ} (e : level x = level y) : x / y ∈ U := by
  have h := mul (x/y) y
  rw [div_mul_cancel] at h
  exact (units _).mpr (by omega)

theorem on_class {x y : Fˣ} (e : level x = level y)
    (h : code f x = code f y) : f x = f y :=
  have a := angular_id (same_shell e)
  have b : x / y ∈ stabilizer f := QuotientGroup.eq_iff_div_mem.mp h
  (congrArg f ((congrArg (· * y) a).trans (div_mul_cancel x y))).symm.trans (b y)

abbrev AngleGroup (f : Fˣ → ℂ) := Additive (Angles f)
abbrev Test (f : Fˣ → ℂ) := AddChar (AngleGroup f) ℂ

def label (f : Fˣ → ℂ) (z : Fˣ) : AngleGroup f := Additive.ofMul (code f z)

theorem label_lc (h : Uniform f) : IsLocallyConstant (label f) :=
  (code_cont h).comp Additive.ofMul

lemma label_mul (x y : Fˣ) :
    label f (x*y) = label f x + label f y := congrArg Additive.ofMul (map_mul (code f) x y)
lemma label_one : label f 1 = 0 := congrArg Additive.ofMul (map_one (code f))
lemma label_prime : label f uniformizer = 0 := congrArg Additive.ofMul code_uniformizer

lemma test_nz [Finite (AngleGroup f)] (ψ : Test f) (x : AngleGroup f) : ψ x ≠ 0 :=
  norm_pos_iff.mp ((ψ.norm_apply x).symm ▸ zero_lt_one)

def inflate [Finite (AngleGroup f)] (ψ : Test f) : UnitDatum where
  toFun z := Units.mk0 _ (test_nz ψ (label f z))
  map_one' := Units.ext ((congrArg ψ label_one).trans ψ.map_zero_eq_one)
  map_mul' x y := Units.ext ((congrArg ψ (label_mul x y)).trans (ψ.map_add_eq_mul _ _))

theorem valid (h : Uniform f) [Finite (AngleGroup f)] (ψ : Test f) :
    AllowedDatum (inflate ψ) :=
  ⟨fun x => ψ.norm_apply (label f x),
    ((IsLocallyConstant.iff_eventually_eq _).mp (label_lc h) 1).mono fun _ hx =>
      Units.ext ((congrArg ψ (hx.trans label_one)).trans ψ.map_zero_eq_one),
    Units.ext ((congrArg ψ label_prime).trans ψ.map_zero_eq_one)⟩

theorem all_shifts (h : Uniform f) : IsLocallyConstant (fun a : Fˣ => fun z => f (a*z)) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun a => ?_
  have ht : Tendsto (fun u => u / a) (𝓝 a) (𝓝 1) := by
    simpa only [div_self',id_eq] using (continuous_id.div' continuous_const : Continuous (fun u => u/a)).tendsto a
  filter_upwards [ht.eventually h] with b hb
  funext z
  simpa only [← mul_assoc,div_mul_cancel] using hb (a*z)

theorem lc (h : Uniform f) : IsLocallyConstant f :=
  have e : (fun z : Fˣ => f (z*1)) = f := funext fun _ => congrArg f (mul_one _)
  e ▸ (all_shifts h).comp (fun g => g 1)

theorem finite_of_uniform (h : Uniform f) : UnitFinite f :=
  letI : CompactSpace U := isCompact_iff_compactSpace.mp compact
  let k := fun u : U => fun z => f (u.val*z)
  have a : IsLocallyConstant k := (all_shifts h).comp_continuous continuous_subtype_val
  ⟨Submodule.span ℂ (Set.range k), FiniteDimensional.span_of_finite _ a.range_finite,
    fun u hu => Submodule.subset_span ⟨⟨u,hu⟩,rfl⟩⟩

theorem uniform_iff : Uniform f ↔ IsLocallyConstant f ∧ UnitFinite f :=
  ⟨fun h => ⟨lc h,finite_of_uniform h⟩,fun h => uniform h.1 h.2⟩

end BKN.Five.Line
#print axioms BKN.Five.Line.uniform_iff
#print axioms BKN.Five.Line.finite_angles
#print axioms BKN.Five.Line.on_class
#print axioms BKN.Five.Line.valid
