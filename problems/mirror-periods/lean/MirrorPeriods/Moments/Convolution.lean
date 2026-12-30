module

public import MirrorPeriods.Moments.Ratios
public import MirrorPeriods.Moments.SeriesLimits

/-!
# Convolution with an increasing log-concave sequence
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Moments

open PowerSeries

def conv (a b : ℕ → ℝ) (n : ℕ) := coeff n (mk a * mk b)

theorem mk_conv (a b : ℕ → ℝ) : mk (conv a b) = mk a * mk b :=
  PowerSeries.ext fun _ => coeff_mk _ _

theorem conv_comm (a b : ℕ → ℝ) : conv a b = conv b a := by
  exact funext fun n => congrArg (coeff n) (mul_comm (mk a) (mk b))

theorem conv_sum (a b : ℕ → ℝ) (n : ℕ) :
    conv a b n = ∑ j ∈ range (n+1), b j * a (n-j) := by
  simp only [conv, mul_comm (mk a) (mk b), coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_mk]

variable {a b : ℕ → ℝ} {u : ℝ}

theorem conv_pos (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (n : ℕ) :
    0 < conv a b n := by
  rw [conv_sum]
  exact sum_pos (fun _ _ => mul_pos (hb _) (ha _)) (nonempty_range_iff.mpr (Nat.succ_ne_zero _))

theorem conv_tilt (a b : ℕ → ℝ) (u : ℝ) : tilt (conv a b) u = conv (tilt a u) (tilt b u) := by
  funext n
  rw [tilt, conv_sum, div_eq_mul_inv, sum_mul, conv_sum]
  exact sum_congr rfl fun i hi => by rw [tilt, tilt, div_mul_div_comm, ← pow_add,
    Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi)), div_eq_mul_inv]

theorem conv_mono (ha : ∀ i, 0 < a i) (hm : Monotone a) (hb : ∀ i, 0 < b i) :
    Monotone (conv a b) := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [conv_sum, conv_sum, sum_range_succ _ (n+1)]
  exact le_add_of_le_of_nonneg
    (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hm (Nat.sub_le_sub_right
      (Nat.le_succ _) i)) (hb i).le) (mul_pos (hb _) (ha _)).le

theorem conv_quotient (ha : Ratios a) (hb : ∀ i, 0 ≤ b i) (d : ℕ) :
    Monotone (fun n => conv a b n / a (n+d)) := by
  refine monotone_nat_of_le_succ fun n => (div_le_div_iff₀ (ha.pos _) (ha.pos _)).mpr ?_
  rw [conv_sum, conv_sum, sum_mul, sum_mul, sum_range_succ _ (n+1)]
  refine le_add_of_le_of_nonneg (sum_le_sum fun i hi => ?_)
    (mul_nonneg (mul_nonneg (hb _) (ha.pos _).le) (ha.pos _).le)
  rw [mul_assoc, mul_assoc, Nat.add_right_comm n 1 d,
    Nat.succ_sub (Nat.le_of_lt_succ (mem_range.mp hi)), mul_comm (a (n-i))]
  exact mul_le_mul_of_nonneg_left ((div_le_div_iff₀ (ha.pos _) (ha.pos _)).mp
    (ha.anti ((Nat.sub_le n i).trans (Nat.le_add_right n d)))) (hb i)

end MirrorPeriods.Moments
