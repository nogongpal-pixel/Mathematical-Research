module

public import MirrorPeriods.Moments.Weights

/-!
# A two-parameter convolution and its consecutive quotients
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Moments

open PowerSeries

def pair (q u v : ℝ) := conv (weight q u) (weight q v)

def nextRatio (q u v x r : ℝ) := (u+v-2*x - (q-x)/r) / (1-x)

def initial (q u v : ℝ) := (u+v-2*q) / (1-q)

structure Partners (q u v : ℝ) : Prop where
  first : Param q u
  second : Param q v
  prod : u * v = q

variable {q u v : ℝ}

theorem Partners.pos (h : Partners q u v) : ∀ n, 0 < pair q u v n :=
  conv_pos h.first.positive h.second.positive

theorem Partners.equation (h : Partners q u v) :
    line u * (line v * PowerSeries.mk (pair q u v)) =
    line q * (line q * rescale q (PowerSeries.mk (pair q u v))) := by
  rw [pair, mk_conv, map_mul, mul_left_comm (line v), ← mul_assoc (line u), h.first.equation, h.second.equation]
  ring

theorem Partners.recur (h : Partners q u v) (n : ℕ) :
    (1-q^(n+2))*pair q u v (n+2) =
    (u+v-2*q^(n+2))*pair q u v (n+1) - (q-q^(n+2))*pair q u v n := by
  have he := congrArg (coeff (n+1+1)) h.equation
  simp only [coeff_line, coeff_rescale, coeff_mk] at he
  rw [mul_sub u, ← mul_assoc u v, h.prod] at he
  simp only [pow_succ] at he ⊢
  linarith only [he]

theorem pair_start (q u v : ℝ) : ratio (pair q u v) 0 = initial q u v := by
  simp [ratio, pair, conv_sum, weight, sum_range_succ, initial]
  rw [← add_div, sub_add_sub_comm, two_mul]

theorem Partners.step (h : Partners q u v) (n : ℕ) :
    ratio (pair q u v) (n+1) =
      nextRatio q u v (q^(n+2)) (ratio (pair q u v) n) := by
  rw [nextRatio, ratio, ratio, div_div_eq_mul_div]
  field_simp [(h.first.grid.power (n+1)).sub.ne', (h.pos (n+1)).ne']
  simpa only [mul_comm] using h.recur n

end MirrorPeriods.Moments
