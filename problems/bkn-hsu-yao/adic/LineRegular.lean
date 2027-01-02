/-
Model ID: GPT-6 (exact ID unavailable)
Every smooth compact test on Q₅× has a Laurent transform.
Clearing is invariant under linear combinations.
-/
import LineShell
import EuclideanCriterion

noncomputable section
open MeasureTheory Filter Topology
namespace BKN.Five.Line
local instance : MeasurableSpace Fˣ := borel Fˣ
local instance : BorelSpace Fˣ := ⟨rfl⟩

variable {f g : Fˣ → ℂ} {D : Inverses} {ω : UnitDatum}


theorem compact_uniform (hf : IsLocallyConstant f) (hc : HasCompactSupport f) : Uniform f := by
  have h := ComplexShell.uniformLC hc.isCompact (1:Fˣ) (fun p => p.1*p.2)
    (continuous_fst.mul continuous_snd) one_mul hf
  have ht : Tendsto (fun u : Fˣ => u⁻¹) (𝓝 1) (𝓝 1) := by
    simpa only [inv_one] using (continuous_inv.tendsto (1:Fˣ))
  filter_upwards [h, ht.eventually h] with u hu hi z
  by_cases hz : f z = 0
  · by_cases hv : f (u*z) = 0
    · exact hv.trans hz.symm
    simpa only [inv_mul_cancel_left] using (hi (u*z) (subset_tsupport _ hv)).symm
  exact hu z (subset_tsupport _ hz)

theorem compact_int (hf : IsLocallyConstant f) (hc : HasCompactSupport f)
    (ho : AllowedDatum ω) (x : ℂ) : Integrable (integrand f ω x) dx :=
  have a := (hf.mul (omega_lc ho)).mul (level_lc.comp fun n => x ^ n)
  a.continuous.integrable_of_hasCompactSupport (hc.mul_right.mul_right)

lemma outside {a b : ℤ} (h : ∀ z, f z ≠ 0 → level z ∈ Set.Icc a b)
    {n : ℤ} (hn : n ∉ Finset.Icc a b) : coeff f ω n = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun z hz =>
    have he : f z = 0 := Classical.byContradiction fun hk =>
      hn (Finset.mem_Icc.mpr ((show level z = n from hz) ▸ h z hk))
    (congrArg (· * (ω z:ℂ)) he).trans (zero_mul _)

open Polynomial in
theorem reg_compact (D : Inverses) (hf : IsLocallyConstant f) (hc : HasCompactSupport f) :
    Reg D f := by
  obtain ⟨a,b,hab⟩ := compact_bounds hc
  intro ω ho
  let N := a.natAbs
  let s := Finset.Icc a b
  let Q := ∑ n ∈ s, C (coeff f ω n) * X ^ ((N:ℤ)+n).toNat
  refine ⟨N,D ω * Q,?_⟩
  filter_upwards [eventually_mem_nhdsWithin] with x hx
  have hi := compact_int hf hc ho x
  refine ⟨hi,?_⟩
  have eq : (∫ z, integrand f ω x z ∂dx) = ∑ n ∈ s, coeff f ω n * x ^ n := (shells hi).unique (hasSum_sum_of_ne_finset_zero fun n hn => by rw [outside hab hn,zero_mul])
  rw [eq,eval_mul, mul_comm (x^N), mul_assoc]
  refine congrArg ((D ω).eval x * ·) ?_
  rw [Finset.mul_sum]
  rw [eval_finset_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have le : 0 ≤ (N:ℤ) + n := by
    have := (Finset.mem_Icc.mp hn).1
    dsimp [N]
    omega
  rw [eval_mul,eval_C,eval_pow,eval_X,← zpow_natCast x ((N:ℤ)+n).toNat,Int.toNat_of_nonneg le,zpow_add₀ (Set.mem_compl_singleton_iff.mp hx),zpow_natCast, mul_left_comm]

open Polynomial in
theorem Reg.combine (hf : Reg D f) (hg : Reg D g) (c : ℂ) :
    Reg D (fun z => c * f z + g z) := by
  intro ω ho
  obtain ⟨N,P,hP⟩ := hf ω ho
  obtain ⟨M,Q,hQ⟩ := hg ω ho
  refine ⟨N+M,C c * X^M * P + X^N * Q,?_⟩
  filter_upwards [hP,hQ] with x hp hq
  have aux : integrand (fun z => c * f z + g z) ω x = fun z => c * integrand f ω x z + integrand g ω x z := by
    funext z
    unfold integrand
    ring
  rw [aux]
  refine ⟨(hp.1.const_mul c).add hq.1, ?_⟩
  rw [integral_add (hp.1.const_mul c) hq.1, integral_const_mul, eval_add, eval_mul,eval_mul, eval_C, eval_pow,eval_X, eval_mul,eval_pow,eval_X,← hp.2,← hq.2, pow_add]
  ring

end BKN.Five.Line
#print axioms BKN.Five.Line.compact_uniform
#print axioms BKN.Five.Line.reg_compact
#print axioms BKN.Five.Line.Reg.combine
