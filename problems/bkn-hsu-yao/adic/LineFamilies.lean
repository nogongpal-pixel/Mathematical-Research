/-
Model ID: GPT-6 (exact ID unavailable)
All tempered twists, all matrix coefficients and finite Laurent sums
in the unramified variable. Equivalence to the unit-normalized tests.
-/
import LineDisc

noncomputable section
open MeasureTheory Filter Topology
namespace BKN.Five.Line
local instance : MeasurableSpace Fˣ := borel Fˣ
local instance : BorelSpace Fˣ := ⟨rfl⟩

variable {f : Fˣ → ℂ} {D : Inverses} {η ω : UnitDatum} {x : ℂ}

def Tempered (η : UnitDatum) := (∀ z, ‖(η z:ℂ)‖ = 1) ∧ smooth η
def normalized (η : UnitDatum) := η.comp angular

def Coherent (D : Inverses) : Prop :=
  ∀ η, Tempered η → ∀ x : ℂ, (D η).eval x =
    (D (normalized η)).eval ((η uniformizer:ℂ)*x)

/-- Matrix coefficients on a one-dimensional space run over c*η. -/
def FullReg (D : Inverses) (f : Fˣ → ℂ) : Prop :=
  ∀ η, Tempered η → ∀ c : ℂ, ∃ (s : Finset ℕ) (p : ℕ → ℂ) (j : ℕ → ℤ),
    ∀ᶠ x : ℂ in 𝓝[≠] 0,
    Integrable (fun z => c * integrand f η x z) dx ∧
    (D η).eval x * (∫ z, c * integrand f η x z ∂dx) = ∑ n ∈ s, p n * x ^ j n

def FullSpace (D : Inverses) (f : Fˣ → ℂ) :=
  IsLocallyConstant f ∧ UnitFinite f ∧ FullReg D f ∧ Rapid f


lemma tempered (ho : AllowedDatum ω) : Tempered ω := ⟨ho.1,ho.2.1⟩

lemma normalize (h : Tempered η) : AllowedDatum (normalized η) := by
  refine ⟨fun z => h.1 (angular z),?_,(congrArg η angular_prime).trans (map_one _)⟩
  filter_upwards [angular_near,h.2] with z hz hu
  exact (congrArg η hz).trans hu

lemma shift_integrand (f : Fˣ → ℂ) (η : UnitDatum) (x : ℂ) :
    integrand f η x = integrand f (normalized η) ((η uniformizer:ℂ)*x) := by
  funext z
  have eq : normalized η z = η z / η uniformizer ^ level z := by
    change η (z / uniformizer ^ level z) = _
    rw [map_div,map_zpow]
  rw [integrand,integrand,eq,Units.val_div_eq_div_val,Units.val_zpow_eq_zpow_val,mul_zpow,← mul_assoc,mul_assoc (f z) _ ((η uniformizer:ℂ)^level z),div_mul_cancel₀ _ (zpow_ne_zero _ (η uniformizer).ne_zero)]

lemma dilation {a : ℂ} (ha : a ≠ 0) :
    Tendsto (fun x : ℂ => a*x) (𝓝[≠] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds ?_,?_⟩
  · simpa only [id_eq,mul_zero] using ((continuous_const.mul continuous_id : Continuous (fun x => a*x)).tendsto 0)
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact mul_ne_zero ha (Set.mem_compl_singleton_iff.mp hx)

open Polynomial in
lemma undo_shift (P : Polynomial ℂ) (N : ℕ) (c a x y : ℂ) (ha : a ≠ 0) (hx : x ≠ 0)
    (h : (a*x)^N * y = P.eval (a*x)) :
    c * y = ∑ n ∈ P.support, c * P.coeff n * a^((n:ℤ)-N) * x^((n:ℤ)-N) := by
  apply mul_left_cancel₀ (pow_ne_zero N (mul_ne_zero ha hx))
  rw [mul_left_comm,h,eval_eq_sum,sum_def,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [mul_assoc _ (a^((n:ℤ)-N)) _,← mul_zpow, zpow_sub₀ (mul_ne_zero ha hx),zpow_natCast,zpow_natCast,mul_left_comm ((a*x)^N),mul_div_cancel₀ _ (pow_ne_zero N (mul_ne_zero ha hx)),mul_assoc]

theorem Reg.full (hr : Reg D f) (hd : Coherent D) : FullReg D f := by
  intro η hη c
  let a := (η uniformizer:ℂ)
  have ha : a ≠ 0 := (η uniformizer).ne_zero
  obtain ⟨N,P,h⟩ := hr (normalized η) (normalize hη)
  refine ⟨P.support,fun n => c * P.coeff n * a^((n:ℤ)-N),fun n => (n:ℤ)-N,?_⟩
  filter_upwards [(dilation ha).eventually h,self_mem_nhdsWithin] with x hx hn
  rw [shift_integrand,hd η hη]
  refine ⟨hx.1.const_mul c,?_⟩
  rw [integral_const_mul, mul_left_comm]
  apply undo_shift P N c a x _ ha (Set.mem_compl_singleton_iff.mp hn)
  rw [← mul_assoc]
  exact hx.2

open Polynomial in
theorem FullReg.reg (hr : FullReg D f) : Reg D f := by
  intro ω ho
  obtain ⟨s,p,j,h⟩ := hr ω (tempered ho) 1
  obtain ⟨b,hb⟩ := (s.finite_toSet.image j).bddBelow
  let N := b.natAbs
  refine ⟨N,∑ n ∈ s, C (p n) * X ^ ((N:ℤ)+j n).toNat,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with x hx hn
  simp only [one_mul] at hx
  refine ⟨hx.1,?_⟩
  rw [mul_assoc,hx.2,Finset.mul_sum,eval_finset_sum]
  refine Finset.sum_congr rfl fun n hns => ?_
  have hi : b ≤ j n := hb (Set.mem_image_of_mem j hns)
  have hpos : 0 ≤ (N:ℤ) + j n := by
    dsimp [N]
    omega
  rw [eval_mul,eval_C,eval_pow,eval_X,← zpow_natCast x ((N:ℤ)+j n).toNat,Int.toNat_of_nonneg hpos,zpow_add₀ (Set.mem_compl_singleton_iff.mp hn),zpow_natCast,mul_left_comm]

theorem full_iff (h : Coherent D) : FullSpace D f ↔ Schwartz D f :=
  ⟨fun hf => ⟨hf.1,hf.2.1,hf.2.2.1.reg,hf.2.2.2⟩,
   fun hf => ⟨hf.1,hf.2.1,hf.2.2.1.full h,hf.2.2.2⟩⟩

theorem full_locality (h : Coherent D) (hd : Nonzero D) (hf : FullSpace D f)
    {g : F → ℂ} (hg : IsLocallyConstant g) :
    FullSpace D (restriction g * f) :=
  (full_iff h).mpr (locality hd ((full_iff h).mp hf) hg)

theorem full_set (h : Coherent D) : {f | FullSpace D f} = {f | Schwartz D f} :=
  Set.ext fun _ => full_iff h

theorem full_twist (h : Coherent D) (hd : Nonzero D) (θ : UnitDatum) :
    TwistInclusion {f | FullSpace D f} θ ↔
    smooth θ ∧ (D (cancel θ)).eval (θ uniformizer:ℂ)⁻¹ = 0 :=
  (congrArg (fun S => TwistInclusion S θ) (full_set h)).to_iff.trans (twist_iff hd)

theorem full_exists (h : Coherent D) (hd : Nonzero D) :
    (∃ θ, TwistInclusion {f | FullSpace D f} θ) ↔
    ∃ ω, AllowedDatum ω ∧ 0 < (D ω).natDegree :=
  (congrArg (fun S => ∃ θ, TwistInclusion S θ) (full_set h)).to_iff.trans
    (exists_twist_iff_positive_degree hd)

end BKN.Five.Line
#print axioms BKN.Five.Line.Reg.full
#print axioms BKN.Five.Line.FullReg.reg
#print axioms BKN.Five.Line.full_iff
#print axioms BKN.Five.Line.full_locality
#print axioms BKN.Five.Line.full_twist
#print axioms BKN.Five.Line.full_exists
