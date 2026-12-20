import DK.Ends
import DK.Small
import DK.Middle

/-! A uniform lower bound for the ordinary generating function. -/
noncomputable section
namespace DK
open PowerSeries Finset

private def prefixSum (n t : ℕ) : R := ∑ i ∈ range t, (1-q)*block n n (i+1)

private theorem recurrence (t : ℕ) :
    H (t+3) = 1 + q^(t+3) + prefixSum (t+3) t +
      (1-q)*block (t+3) (t+3) (t+1) +
      q^(lastExp t) * (H (t+3) - q) := by
  have h : 0 < t+3 := by omega
  conv_lhs => unfold H
  rw [durfee h h, Finset.mul_sum, sum_range_succ, sum_range_succ,
    sum_range_succ', last_block (t+1)]
  unfold prefixSum lastExp
  linear_combination block_zero h

private theorem low_repair (n : ℕ) : Pos (1 + q^n + low n + q^(3*n+1)) :=
  if h : n%2=0 then
    (((((pos_one.add (pos_pow n)).add (pos_pow (2*n+2))).add (pos_pow (3*n))).add
      (pos_pow (3*n+2))).add (pos_pow (5*n))).congr (by simp only [low, if_pos h]; ring)
  else
    (((pos_one.add (pos_pow n)).add (pos_pow (3*n-1))).add (pos_pow (3*n+1))).congr
      (by simp only [low, if_neg h])

private theorem inner_pos {n m : ℕ} (hm : 2 ≤ m) (h : m+2 ≤ n) :
    Pos ((1-q)*block n n m) := by
  rw [block_conv (by omega) (by omega)]
  exact ((pos_pow _).mul (pos_B hm (by omega))).mul
    (pos_one.add ((pos_pow _).mul (pos_geom (by omega))))

private theorem prefix_bound (t : ℕ) :
    Pos (prefixSum (t+3) t + q^(2*(t+1)*(2*t+4)) - low (t+3)) := by
  cases t with
  | zero => exact pos_zero.congr (by simp [prefixSum, low])
  | succ t =>
    have hn : 4 ≤ t+1+3 := by omega
    have p : Pos ((1-q)*block (t+1+3) (t+1+3) 1 - low (t+1+3)) := by
      rw [block_conv (by decide) (by omega)]
      exact small_bound hn
    have r : Pos (∑ k ∈ range t, (1-q)*block (t+1+3) (t+1+3) (k+1+1)) := by
      intro d
      rw [map_sum]
      exact sum_nonneg fun i hi => inner_pos (by omega : 2 ≤ i+1+1)
        (by have := mem_range.mp hi; omega : i+1+1+2 ≤ t+1+3) d
    exact ((r.add p).add (pos_pow (2*(t+1+1)*(2*(t+1)+4)))).congr
      (by rw [prefixSum, sum_range_succ']; ring)

theorem ordinary_bound (t : ℕ) :
    Pos (H (t+3) - (1 + q^(t+3) + low (t+3))) := by
  have p := ((prefix_bound t).add (pen_bound t)).add
    ((pos_pow (lastExp t)).mul (low_repair (t+3)))
  have hd : 0 < lastExp t := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
  have r : Pos ((1-q^(lastExp t)) * (H (t+3) - (1+q^(t+3)+low (t+3)))) :=
    p.congr (by linear_combination recurrence t)
  exact (r.mul (pos_geom hd)).congr (by rw [mul_right_comm, geom_cancel hd, one_mul])

end DK
