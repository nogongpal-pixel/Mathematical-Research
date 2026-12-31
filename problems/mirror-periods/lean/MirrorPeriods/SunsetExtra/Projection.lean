module

public import MirrorPeriods.SunsetExtra.EdgeComparison

/-!
# A projection of the random walk and two one-dimensional identities
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open MeasureTheory Filter
open scoped Topology

open Finset Real
open scoped ComplexConjugate

variable {n : ℕ}

/-- One-dimensional variable with central-binomial moments. -/
def arc (t : Phase) := (1 + (step t).re) / 2

def arcProduct (x : Angles n) := ∏ i, arc (x i)

/-- Projection of the mean walk onto the real axis. -/
def projection (x : Angles n) := (meanStep x).re

def posSquare (x : Angles n) := (max 0 (projection x))^2

@[fun_prop] theorem continuous_arc : Continuous arc := by
  unfold arc
  fun_prop

@[fun_prop] theorem continuous_arcProduct : Continuous (arcProduct (n := n)) := by
  unfold arcProduct
  fun_prop

@[fun_prop] theorem continuous_projection : Continuous (projection (n := n)) := by
  unfold projection meanStep
  fun_prop

@[fun_prop] theorem continuous_posSquare : Continuous (posSquare (n := n)) := by
  unfold posSquare
  fun_prop

theorem arc_eq (t : Phase) : arc t = ‖step t + 1‖^2 / 4 := by
  rw [arc,Complex.sq_norm,Complex.normSq_add,← Complex.sq_norm,norm_step]
  simp
  ring

theorem arc_nn (t : Phase) : 0 ≤ arc t := by
  rw [arc_eq]
  positivity

theorem arc_le (t : Phase) : arc t ≤ 1 := by
  have h := Complex.re_le_norm (step t)
  rw [norm_step] at h
  unfold arc
  linarith

theorem arc_moment (m : ℕ) : ∫ t, arc t ^ m ∂angular = central m := by
  have h := rotated m 1 1
  simp only [mul_one,norm_one,one_pow,← Nat.cast_pow,← Nat.cast_sum,Nat.sum_range_choose_sq] at h
  simp only [arc_eq,div_pow,← pow_mul,integral_div,h,central]

theorem arcProduct_moment (n m : ℕ) :
    torusPower (arcProduct (n := n)) m = central m ^ n := by
  simp only [torusPower,arcProduct,←prod_pow]
  rw [integral_fintype_prod_eq_prod (fun (_ : Fin n) t => arc t ^ m)]
  simp only [arc_moment,prod_const,card_univ,Fintype.card_fin]

theorem arcProduct_limit (n : ℕ) : PowerLimit (torusPower (arcProduct (n := n)))
    ((n:ℝ)/2) ((Real.sqrt π)⁻¹ ^ n) := by
  have h := central_powerLimit
  unfold PowerLimit at h ⊢
  apply (h.pow n).congr'
  refine Eventually.of_forall fun m => ?_
  simp only [arcProduct_moment,mul_pow,←rpow_mul_natCast (Nat.cast_nonneg _)]
  ring_nf

theorem mixed_rotation (z : ℂ) (m k : ℕ) :
    (∫ t, (step t * z)^k * conj (step t * z)^(m-k) ∂angular) =
      if k = m-k then z^k * conj z^(m-k) else 0 := by
  simp only [map_mul,mul_pow,mul_mul_mul_comm (step _ ^ _) (z^_) (conj (step _ ^ _)),
    integral_mul_const,←map_pow,orthogonal]
  simp

theorem realMoment_rotation (z : ℂ) (m : ℕ) :
    (∫ t, (step t * z).re ^ (2*m) ∂angular) = central m * ‖z‖^(2*m) := by
  apply Complex.ofReal_injective
  have he : ∀ w : ℂ, (w.re : ℂ) = (w + conj w) / 2 := by
    intro w
    rw [Complex.add_conj,Complex.ofReal_mul,Complex.ofReal_ofNat,mul_div_cancel_left₀ _ two_ne_zero]
  rw [← integral_complex_ofReal]
  simp only [Complex.ofReal_pow,he,div_pow,integral_div,add_pow]
  rw [integral_finsetSum]
  · simp only [integral_mul_const,mixed_rotation]
    rw [sum_eq_single_of_mem m (mem_range.mpr (by omega))]
    · simp only [show 2*m-m=m by omega,ite_true,central,Complex.ofReal_mul,Complex.ofReal_div,
        Complex.ofReal_natCast,Complex.ofReal_pow,Complex.ofReal_ofNat,←map_pow,Complex.mul_conj',
        norm_pow]
      rw [←pow_mul,mul_comm m 2,pow_mul (2:ℂ),show (2:ℂ)^2 = 4 by norm_num]
      ring
    intro k _ hk
    rw [ite_eq_right (show k ≠ 2*m-k by omega),zero_mul]
  exact fun _ _ => Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)

theorem rotate_mean (x : Angles n) (t : Phase) :
    meanStep ((fun _ => t) + x) = step t * meanStep x := by
  simp only [meanStep,walk,Pi.add_apply,step_add,←mul_sum]
  rw [mul_smul_comm]

theorem projection_moment (n m : ℕ) :
    torusPower (projection (n := n)) (2*m) = central m * moment n m := by
  rw [torusPower,average_shift (G := fun t x => (step t * meanStep x).re^(2*m))
    (fun t _ => t)]
  · simp only [realMoment_rotation,integral_const_mul,moment,scaled_mean]
  · unfold Function.uncurry meanStep; fun_prop
  exact fun t x => by simp only [projection,rotate_mean]

private theorem step_half : step ((1/2:ℝ) : Phase) = -1 := by
  rw [step,AddCircle.toCircle_apply_mk]
  rw [Circle.coe_exp,show 2 * π / 1 * (1/2) = π by ring,Complex.exp_pi_mul_I]

theorem posSquare_moment (n m : ℕ) (hm : 0 < m) :
    2 * torusPower (posSquare (n := n)) m = central m * moment n m := by
  let t : Angles n := fun _ => ((1/2:ℝ) : Phase)
  have hp : ∀ x : Angles n, projection (t+x) = -projection x := by
    intro x
    simp only [projection,t,rotate_mean,step_half,neg_one_mul,Complex.neg_re]
  have hi : Integrable (fun x => posSquare x ^ m) (torus n) := int_torus (by fun_prop)
  rw [← projection_moment,torusPower,torusPower,two_mul]
  conv_lhs => lhs; rw [← integral_add_left_eq_self (fun x => posSquare x ^ m) t]
  have hc : Continuous fun x => posSquare (t+x)^m := by fun_prop
  rw [← integral_add (int_torus hc) hi]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [posSquare,hp,pow_mul]
  rcases le_total 0 (projection x) with h|h
  · simp [max_eq_right h,max_eq_left (neg_nonpos.mpr h),hm.ne']
  simp [max_eq_left h,max_eq_right (neg_nonneg.mpr h),hm.ne']

end MirrorPeriods.Sunset
