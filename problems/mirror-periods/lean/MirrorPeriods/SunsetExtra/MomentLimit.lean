module

public import MirrorPeriods.SunsetExtra.Projection

/-!
# The sunset moment equivalent from independent arc variables
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open MeasureTheory Filter
open scoped Topology

open Real Finset

variable {n : ℕ}

/-- The half-dimension of the walk after fixing rotation. -/
def alpha (n : ℕ) : ℝ := ((n:ℝ) - 1) / 2

/-- The leading moment constant before inversion. -/
def walkConstant (n : ℕ) : ℝ := (n:ℝ)^((n:ℝ)/2) / (4*π)^alpha n

theorem alpha_gt (hn : 4 ≤ n) : 1 < alpha n := by
  unfold alpha
  linarith [show (4:ℝ) ≤ n by exact_mod_cast hn]

theorem walkConstant_pos (hn : 4 ≤ n) : 0 < walkConstant n := by
  have hn' : 0 < n := by omega
  unfold walkConstant
  positivity

private theorem product_gaps (x : Angles n) (s : Finset (Fin n)) :
    let P := ∏ i ∈ s, arc (x i)
    let S := ∑ i ∈ s, (1 - arc (x i))
    P * S ≤ 1 - P ∧ 1 - P ≤ S := by
  dsimp only
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    set P := ∏ j ∈ s, arc (x j)
    have hP : 0 ≤ P := prod_nonneg fun _ _ => arc_nn _
    have hP' : P ≤ 1 := prod_le_one₀ (fun _ _ => arc_nn _) (fun _ _ => arc_le _)
    have h₁ := arc_nn (x i)
    have h₂ := arc_le (x i)
    constructor
    · have ha := mul_le_of_le_one_right (sub_nonneg.mpr h₂) ((mul_le_of_le_one_left hP h₂).trans hP')
      nlinarith only [ha,mul_le_mul_of_nonneg_left ih.1 h₁]
    nlinarith only [ih.2,mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr hP')]

theorem arcProduct_nn (x : Angles n) : 0 ≤ arcProduct x :=
  prod_nonneg fun _ _ => arc_nn _

theorem arcProduct_le (x : Angles n) : arcProduct x ≤ 1 :=
  prod_le_one₀ (fun _ _ => arc_nn _) (fun _ _ => arc_le _)

private theorem projection_formula (hn : 4 ≤ n) (x : Angles n) :
    projection x = 1 - 2/(n:ℝ) * ∑ i, (1 - arc (x i)) := by
  have h : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [projection,meanStep,walk,Complex.smul_re,smul_eq_mul,Complex.re_sum,arc,
    sum_sub_distrib,← sum_div,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
  ring

private theorem projection_upper (hn : 4 ≤ n) (x : Angles n) :
    max 0 (projection x) ≤ 1 - 2/(n:ℝ) * (1 - arcProduct x) := by
  have h₁ : 2/(n:ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast (show 2 ≤ n by omega)) (Nat.cast_nonneg _)
  rw [projection_formula hn]
  refine max_le (sub_nonneg.mpr ?_) (sub_le_sub_left ?_ _)
  · exact (mul_le_of_le_one_right (by positivity) (sub_le_self _ (arcProduct_nn x))).trans h₁
  exact mul_le_mul_of_nonneg_left (product_gaps x univ).2 (by positivity)

private theorem projection_lower (hn : 4 ≤ n) (x : Angles n) (hx : 0 < arcProduct x) :
    1 - 4/(n:ℝ) * ((1-arcProduct x) / arcProduct x) ≤ posSquare x := by
  have h₁ : (∑ i, (1 - arc (x i))) ≤ (1-arcProduct x) / arcProduct x :=
    (le_div_iff₀' hx).mpr (product_gaps x univ).1
  have h₂ := le_max_right (0:ℝ) (projection x)
  conv_lhs at h₂ => rw [projection_formula hn]
  unfold posSquare
  linear_combination 2*h₂ + sq_nonneg (max 0 (projection x) - 1) +
    mul_le_mul_of_nonneg_left h₁ (show (0:ℝ) ≤ 4/n by positivity)

theorem projection_comparison (hn : 4 ≤ n) :
    EdgeComparison (posSquare (n := n)) arcProduct (4/n) := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  refine ⟨by positivity, continuous_posSquare,continuous_arcProduct,fun _ => sq_nonneg _,
    arcProduct_nn,arcProduct_le,?_,?_,?_⟩
  · refine ⟨2/n,by positivity,fun x => ?_⟩
    have hu := projection_upper hn x
    have hle : max 0 (projection x) ≤ 1 := hu.trans
      (sub_le_self _ (mul_nonneg (by positivity) (sub_nonneg.mpr (arcProduct_le x))))
    unfold posSquare
    nlinarith only [hu,mul_le_of_le_one_right (le_max_left 0 (projection x)) hle]
  · refine ⟨fun t => 1 - 4/(n:ℝ) * ((1-t)/t), by simp, ?_,?_⟩
    · have h := (((hasDerivAt_id' (1:ℝ)).const_sub 1).fun_div
        (hasDerivAt_id' (1:ℝ)) one_ne_zero).const_mul (4/(n:ℝ))
      simpa using h.const_sub 1
    filter_upwards [lt_mem_nhds (zero_lt_one : (0:ℝ)<1)] with t ht
    rintro x rfl
    exact projection_lower hn x ht
  refine ⟨fun t => (1 - 2/(n:ℝ)*(1-t))^2,by simp,?_,?_⟩
  · have h := (((hasDerivAt_id' (1:ℝ)).const_sub 1).const_mul (2/(n:ℝ))).const_sub 1
    convert h.pow 2 using 1
    norm_num
    ring
  refine Eventually.of_forall fun t x hx => ?_
  subst t
  exact pow_le_pow_left₀ (le_max_left _ _) (projection_upper hn x) 2

private theorem walk_constant_identity (hn : 4 ≤ n) :
    2 * ((Real.sqrt π)⁻¹ ^ n / (4/(n:ℝ))^((n:ℝ)/2)) / (Real.sqrt π)⁻¹ =
      walkConstant n := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [walkConstant,alpha,sub_div,rpow_sub (by positivity : (0:ℝ)<4*π),
    mul_rpow (by norm_num : (0:ℝ)≤4) Real.pi_pos.le,← Real.sqrt_eq_rpow,
    Real.sqrt_mul (by norm_num : (0:ℝ)≤4),show Real.sqrt 4 = 2 by
      rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]]
  rw [inv_pow,Real.sqrt_eq_rpow,←rpow_mul_natCast Real.pi_pos.le,
    show 1/(2:ℝ)*n=n/2 by ring,div_rpow (by norm_num) hn'.le]
  field_simp

/-- Large powers of the actual normalized torus walk. -/
theorem moment_powerLimit (hn : 4 ≤ n) : PowerLimit (moment n) (alpha n) (walkConstant n) := by
  have ht := (projection_comparison hn).transfer (arcProduct_limit n)
  have hc := central_powerLimit
  unfold PowerLimit at ht hc ⊢
  rw [← walk_constant_identity hn]
  apply ((ht.const_mul 2).div hc (by positivity)).congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hp : central m ≠ 0 := by
    intro h
    have he := central_wallis m
    simp [h] at he
  rw [Pi.div_apply,mul_left_comm (2:ℝ),posSquare_moment n m hm,alpha,sub_div,
    rpow_sub hm']
  field_simp

end MirrorPeriods.Sunset
