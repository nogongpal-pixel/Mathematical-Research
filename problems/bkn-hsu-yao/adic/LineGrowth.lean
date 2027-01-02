/-
Model ID: GPT-6 (exact ID unavailable)
Rapid decay after a large twist is a consequence of convergence,
a common unit stabilizer, and support bounded below.
-/
import LineSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
open MeasureTheory Filter Topology
namespace BKN.Five.Line
local instance : MeasurableSpace Fˣ := borel Fˣ
local instance : BorelSpace Fˣ := ⟨rfl⟩

variable {f : Fˣ → ℂ} {D : Inverses} {x : ℂ}


lemma pointwise_bound (hf : Uniform f) (hi : Integrable (integrand f 1 x) dx) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖f z‖ * ‖x‖ ^ level z ≤ C := by
  obtain ⟨V,hV,ho,h1⟩ := mem_nhds_iff.mp (inter_mem (opened.mem_nhds mem) hf)
  have vp : 0 < dx V := ho.measure_pos dx ⟨1,h1⟩
  have vt : dx V < ⊤ := (measure_mono (hV.trans Set.inter_subset_left)).trans_lt compact.measure_lt_top
  have v : 0 < dx.real V := ENNReal.toReal_pos vp.ne' vt.ne
  let g := fun u => ‖integrand f 1 x u‖
  refine ⟨(∫ u, g u ∂dx) / dx.real V,div_nonneg (integral_nonneg (fun _ => norm_nonneg _)) v.le,fun z => ?_⟩
  have he : Set.EqOn (fun u => g (z*u)) (fun _ => ‖f z‖ * ‖x‖ ^ level z) V := by
    intro u hu
    obtain ⟨hu1,hu2⟩ := hV hu
    dsimp [g,integrand]
    rw [mul_comm z u,hu2 z, mul,(units u).mp hu1,zero_add,mul_one,norm_mul,norm_zpow]
  rw [le_div_iff₀ v,mul_comm,← smul_eq_mul,← setIntegral_const,← setIntegral_congr_fun ho.measurableSet he,← integral_mul_left_eq_self g z]
  exact setIntegral_le_integral (hi.norm.comp_mul_left z) (Eventually.of_forall fun _ => norm_nonneg _)

def rescaled (t : ℝ) (k : ℕ) (n : ℤ) : ℝ :=
  t ^ n * (1 + Real.log (max ((5:ℝ)^(-n)) ((5:ℝ)^n))) ^ k

lemma factor_weight (b : ℝ) (hb : 0 < b) (r : ℝ) (k : ℕ) (z : Fˣ) :
    weight r k z = b ^ level z * rescaled (5 ^ (-r) / b) k (level z) := by
  rw [weight,height_eq,valuation,rescaled, div_zpow,← mul_assoc,mul_div_cancel₀ _ (zpow_ne_zero _ hb.ne')]
  rw [← Real.rpow_intCast_mul (by norm_num), ← Real.rpow_mul_intCast (by norm_num),Int.cast_neg,neg_mul,neg_mul, mul_comm (level z : ℝ)]

lemma rescaled_bound {t : ℝ} (ht : 0 < t) (hu : t < 1) (a : ℤ) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℤ, a ≤ n → rescaled t k n ≤ B := by
  obtain ⟨L,hL⟩ := ((Set.finite_Icc a 0).image (rescaled t k)).bddAbove
  obtain ⟨R,hR⟩ := (tendsto_pow_const_mul_const_pow_of_lt_one k ht.le hu).bddAbove_range
  let l := 1 + Real.log 5
  have lpos : 0 ≤ l := add_nonneg zero_le_one (Real.log_nonneg (by norm_num))
  refine ⟨max 0 (max L (R * l^k)), le_max_left _ _, fun n hn => le_max_of_le_right ?_⟩
  rcases le_or_gt n 0 with h|h
  · exact le_max_of_le_left (hL (Set.mem_image_of_mem _ (show n ∈ Set.Icc a 0 from ⟨hn,h⟩)))
  refine le_max_of_le_right ?_
  have hw : (5:ℝ)^(-n) ≤ 5^n := zpow_right_mono₀ (by norm_num : (1:ℝ) ≤ 5) (by omega : -n ≤ n)
  rw [rescaled,max_eq_right hw,Real.log_zpow]
  have nn : (1:ℝ) ≤ n := by
    exact_mod_cast (show 1 ≤ n by omega)
  have le : 1 + n * Real.log 5 ≤ n * l := by
    dsimp [l]
    rw [mul_add,mul_one]
    exact add_le_add_right nn _
  have lo : 0 ≤ 1 + n * Real.log 5 := add_nonneg zero_le_one (mul_nonneg (zero_le_one.trans nn) (Real.log_nonneg (by norm_num)))
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lo le k) (zpow_nonneg ht.le _)).trans ?_
  rw [mul_pow,← mul_assoc,mul_comm (t^n)]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg lpos k)
  have s := hR (Set.mem_range_self n.toNat)
  change (n.toNat:ℝ)^k * t^n.toNat ≤ R at s
  rw [← Int.cast_natCast n.toNat,← zpow_natCast t n.toNat, Int.toNat_of_nonneg h.le] at s
  exact s

theorem rapid_of_bound {b C : ℝ} {a : ℤ} (hb : 0 < b) (hc : 0 ≤ C)
    (h : ∀ z, ‖f z‖ * b ^ level z ≤ C)
    (lo : ∀ z : Fˣ, level z < a → f z = 0) : Rapid f := by
  have tail : Tendsto (fun r : ℝ => (5:ℝ)^(-r)) atTop (𝓝 0) :=
    (tendsto_rpow_atBot_of_base_gt_one 5 (by norm_num)).comp tendsto_neg_atTop_atBot
  filter_upwards [tail.eventually (gt_mem_nhds hb)] with r hr k
  have ht : 0 < 5 ^ (-r) / b := div_pos (Real.rpow_pos_of_pos (by norm_num) _) hb
  obtain ⟨B,hB,bnd⟩ := rescaled_bound ht ((div_lt_one hb).mpr hr) a k
  refine ⟨C * B,fun z => ?_⟩
  rcases lt_or_ge (level z) a with hz|hz
  · rw [lo z hz,norm_zero,zero_mul]
    exact mul_nonneg hc hB
  rw [factor_weight b hb,← mul_assoc]
  exact (mul_le_mul_of_nonneg_left (bnd _ hz) (mul_nonneg (norm_nonneg _) (zpow_nonneg hb.le _))).trans (mul_le_mul_of_nonneg_right (h z) hB)

lemma trivial : AllowedDatum 1 :=
  ⟨fun _ => norm_one,Eventually.of_forall (fun _ => rfl),rfl⟩

theorem automatic (hf : Uniform f) (hd : Nonzero D) (hr : Reg D f) : Rapid f := by
  obtain ⟨a,ha⟩ := lower_support hf hd hr
  obtain ⟨_,_,hi⟩ := hr 1 trivial
  obtain ⟨x,hx,hne⟩ := (hi.and self_mem_nhdsWithin).exists
  obtain ⟨C,hC,h⟩ := pointwise_bound hf hx.1
  exact rapid_of_bound (norm_pos_iff.mpr (Set.mem_compl_singleton_iff.mp hne)) hC h ha

theorem schwartz_iff (hd : Nonzero D) :
    Schwartz D f ↔ Uniform f ∧ Reg D f :=
  ⟨fun h => ⟨h.uniform,h.2.2.1⟩,fun h => ⟨lc h.1, finite_of_uniform h.1, h.2,
    automatic h.1 hd h.2⟩⟩

end BKN.Five.Line
#print axioms BKN.Five.Line.pointwise_bound
#print axioms BKN.Five.Line.rapid_of_bound
#print axioms BKN.Five.Line.automatic
#print axioms BKN.Five.Line.schwartz_iff
