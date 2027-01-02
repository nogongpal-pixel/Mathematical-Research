/-
Model ID: GPT-6 (exact ID unavailable)
Haar integrals over the valuation fibers in Q₅×.
Finite Fourier inversion and the Laurent expansion bound
force one-sided support, or compact support for a unit denominator.
-/
import UnitQuotient
import LaurentModes

noncomputable section
open MeasureTheory Filter Topology
namespace BKN.Five.Line
local instance : MeasurableSpace Fˣ := borel Fˣ
local instance : BorelSpace Fˣ := ⟨rfl⟩

def slice (n : ℤ) : Set Fˣ := {z | level z = n}


theorem level_lc : IsLocallyConstant level := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun a => ?_
  have ht : Tendsto (fun u => u / a) (𝓝 a) (𝓝 1) := by
    simpa only [div_self',id_eq] using (continuous_id.div' continuous_const : Continuous (fun u => u/a)).tendsto a
  filter_upwards [ht.eventually (opened.eventually_mem mem)] with b hb
  have e := mul (b/a) a
  rwa [div_mul_cancel, (units _).mp hb,zero_add] at e

theorem slice_open (n : ℤ) : IsOpen (slice n) :=
  IsLocallyConstant.iff_isOpen_fiber.mp level_lc n

theorem level_prime (n : ℤ) : level (uniformizer ^ n) = n := by
  rw [level,Units.val_zpow_eq_zpow_val, Padic.valuation_zpow, show (uniformizer:F).valuation = 1 from prime,mul_one]

theorem slice_compact (n : ℤ) : IsCompact (slice n) := by
  have h : (fun u => uniformizer ^ n * u) '' U = slice n := by
    ext z
    constructor
    · rintro ⟨u,hu,rfl⟩
      change level (uniformizer ^ n * u) = n
      rw [mul, level_prime,(units u).mp hu,add_zero]
    intro hz
    refine ⟨z/uniformizer^n,same_shell ((show level z = n from hz).trans (level_prime n).symm),?_⟩
    exact mul_div_cancel _ z
  rw [← h]
  exact compact.image (continuous_const.mul continuous_id)

def coeff (f : Fˣ → ℂ) (ω : UnitDatum) (n : ℤ) : ℂ :=
  ∫ z in slice n, f z * (ω z : ℂ) ∂dx

theorem on_slice (f : Fˣ → ℂ) (ω : UnitDatum) (x : ℂ) (n : ℤ) :
    (∫ z in slice n, integrand f ω x z ∂dx) = coeff f ω n * x ^ n :=
  (setIntegral_congr_fun (slice_open n).measurableSet
    (show Set.EqOn (integrand f ω x) (fun z => f z * (ω z:ℂ) * x^n) (slice n) from
      fun z hz => congrArg (fun k : ℤ => f z * (ω z:ℂ) * x^k) hz)).trans (integral_mul_const _ _)

lemma union_slice : ⋃ n, slice n = Set.univ :=
  Set.eq_univ_of_forall fun z => Set.mem_iUnion.mpr ⟨level z,rfl⟩

lemma disjoint : Pairwise (Function.onFun Disjoint slice) :=
  fun _ _ he => Set.disjoint_left.mpr fun z hz hw => he
    ((show level z = _ from hz).symm.trans hw)

variable {f : Fˣ → ℂ} {ω : UnitDatum} {x : ℂ} {D : Inverses}

theorem shells (hi : Integrable (integrand f ω x) dx) :
    HasSum (fun n => coeff f ω n * x ^ n) (∫ z, integrand f ω x z ∂dx) := by
  have h := hasSum_integral_iUnion (fun n => (slice_open n).measurableSet) disjoint
    (hi.integrableOn (s := ⋃ n, slice n))
  simpa only [on_slice,union_slice,setIntegral_univ] using h

lemma expansion (hr : Reg D f) (hω : AllowedDatum ω) :
    ∃ N P, Modes.Expansion (coeff f ω) N (D ω) P :=
  let ⟨N,P,h⟩ := hr ω hω
  ⟨N,P,h.mono fun _ hu => ⟨_,shells hu.left,hu.right⟩⟩

lemma omega_lc (hω : AllowedDatum ω) : IsLocallyConstant (fun z => (ω z : ℂ)) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun a => ?_
  have ht : Tendsto (fun u => u / a) (𝓝 a) (𝓝 1) := by
    simpa only [div_self',id_eq] using (continuous_id.div' continuous_const : Continuous (fun u => u/a)).tendsto a
  filter_upwards [ht.eventually hω.2.1] with b hb
  rw [map_div, div_eq_one] at hb
  rw [hb]

theorem compact_angular (hf : Uniform f) (n : ℤ) (g : AngleGroup f → ℂ) :
    IntegrableOn (fun z => f z * g (label f z)) (slice n) dx :=
  ContinuousOn.integrableOn_compact (slice_compact n)
    ((lc hf).continuous.mul ((label_lc hf).comp g).continuous).continuousOn

def transform (hf : Uniform f) (n : ℤ) : Module.Dual ℂ (AngleGroup f → ℂ) where
  toFun g := ∫ z in slice n, f z * g (label f z) ∂dx
  map_add' g h := by
    simp only [Pi.add_apply,mul_add,integral_add (compact_angular hf n g) (compact_angular hf n h)]
  map_smul' a g := by
    simp only [Pi.smul_apply, smul_eq_mul,mul_left_comm _ a,integral_const_mul,RingHom.id_apply]

lemma detect (hf : Uniform f) [Finite (AngleGroup f)] (z : Fˣ)
    (h : ∀ ψ : Test f, coeff f (inflate ψ) (level z) = 0) : f z = 0 := by
  classical
  have zero : transform hf (level z) = 0 := by
    apply (AddChar.complexBasis (AngleGroup f)).ext
    intro ψ
    rw [AddChar.complexBasis_apply]
    exact h ψ
  let W := label f ⁻¹' {label f z}
  let B := slice (level z) ∩ W
  have wo : IsOpen W := IsLocallyConstant.iff_isOpen_fiber.mp (label_lc hf) _
  have bo : IsOpen B := (slice_open _).inter wo
  have bp : 0 < dx B := bo.measure_pos dx ⟨z,rfl,rfl⟩
  have bt : dx B < ⊤ := lt_of_le_of_lt (measure_mono Set.inter_subset_left) (slice_compact _).measure_lt_top
  have pos : dx.real B ≠ 0 := (ENNReal.toReal_pos bp.ne' bt.ne).ne'
  let g : AngleGroup f → ℂ := fun x => if x = label f z then 1 else 0
  have val : (∫ x in slice (level z), f x * g (label f x) ∂dx) = 0 := DFunLike.congr_fun zero g
  have eq : (fun x => f x * g (label f x)) = W.indicator f := by
    funext x
    by_cases hx : label f x = label f z
    · exact (congrArg (f x * ·) (if_pos hx : g (label f x) = 1)).trans ((mul_one _).trans (Set.indicator_of_mem (show x ∈ W from hx) f).symm)
    exact (congrArg (f x * ·) (if_neg hx : g (label f x) = 0)).trans ((mul_zero _).trans (Set.indicator_of_notMem (show x ∉ W from hx) f).symm)
  rw [eq,setIntegral_indicator wo.measurableSet] at val
  have cn : Set.EqOn f (fun _ => f z) B := fun _ he => on_class he.1 he.2
  rw [setIntegral_congr_fun bo.measurableSet cn,setIntegral_const,Complex.real_smul] at val
  exact (mul_eq_zero.mp val).resolve_left (Complex.ofReal_ne_zero.mpr pos)

def Nonzero (D : Inverses) : Prop := ∀ ω, AllowedDatum ω → (D ω).eval 0 ≠ 0

theorem lower_support (hf : Uniform f) (hd : Nonzero D) (hr : Reg D f) :
    ∃ a : ℤ, ∀ z : Fˣ, level z < a → f z = 0 := by
  letI : Finite (Angles f) := finite_angles hf
  have ex (ψ : Test f) := expansion hr (valid hf ψ)
  choose N P h using ex
  letI : Fintype (Test f) := AddChar.instFintype (AngleGroup f) ℂ
  obtain ⟨a,ha⟩ := Finite.bddBelow_range (fun ψ => -(N ψ : ℤ))
  refine ⟨a,fun z hz => detect hf z fun ψ => ?_⟩
  exact Modes.lower (hd _ (valid hf ψ)) (h ψ) (lt_of_lt_of_le hz (ha (Set.mem_range_self ψ)))


theorem upper_support (hf : Uniform f) (hd : ∀ ω, D ω = 1) (hr : Reg D f) :
    ∃ b : ℤ, ∀ z : Fˣ, b < level z → f z = 0 := by
  letI : Finite (Angles f) := finite_angles hf
  have ex (ψ : Test f) := expansion hr (valid hf ψ)
  choose N P h using ex
  letI : Fintype (Test f) := AddChar.instFintype (AngleGroup f) ℂ
  obtain ⟨b,hb⟩ := Finite.bddAbove_range (fun ψ => ((P ψ).natDegree : ℤ) - N ψ)
  refine ⟨b,fun z hz => detect hf z fun ψ => ?_⟩
  have he := h ψ
  rw [hd] at he
  exact Modes.upper he (sub_lt_iff_lt_add.mp (lt_of_le_of_lt (hb (Set.mem_range_self ψ)) hz))

lemma bounded_compact (a b : ℤ)
    (lo : ∀ z : Fˣ, level z < a → f z = 0)
    (hi : ∀ z : Fˣ, b < level z → f z = 0) : HasCompactSupport f := by
  have c := (Set.finite_Icc a b).isCompact_biUnion (f := slice) (fun n _ => slice_compact n)
  refine HasCompactSupport.intro c fun z hz => ?_
  rcases lt_or_ge (level z) a with h|h
  · exact lo z h
  rcases lt_or_ge b (level z) with k|k
  · exact hi z k
  exact False.elim (hz (Set.mem_iUnion₂.mpr ⟨level z,⟨h,k⟩,rfl⟩))

theorem unit_compact (hf : Uniform f) (hd : ∀ ω, D ω = 1) (hr : Reg D f) :
    HasCompactSupport f :=
  have h : Nonzero D := fun ω _ => by simp [hd]
  let ⟨a,lo⟩ := lower_support hf h hr
  let ⟨b,hi⟩ := upper_support hf hd hr
  bounded_compact a b lo hi

lemma compact_bounds (hc : HasCompactSupport f) :
    ∃ a b : ℤ, ∀ z, f z ≠ 0 → level z ∈ Set.Icc a b :=
  have t := (hc.isCompact.image level_lc.continuous).finite_of_discrete
  let ⟨a,lo⟩ := t.bddBelow
  let ⟨b,hi⟩ := t.bddAbove
  ⟨a,b,fun _ hz =>
    have h := Set.mem_image_of_mem level (subset_tsupport f hz)
    ⟨lo h,hi h⟩⟩

end BKN.Five.Line
#print axioms BKN.Five.Line.shells
#print axioms BKN.Five.Line.detect
#print axioms BKN.Five.Line.lower_support
#print axioms BKN.Five.Line.unit_compact
