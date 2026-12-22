import A3.Basic
import A3.Change
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Data.Rat.Defs

/-! The nine penta-ladder letters in arXiv:2103.02796v3, eq. (2.7).
All identities here use rational coefficients and hold as polynomial
identities in three independent variables. No evaluations at floating-point
points or unproved rank or dimension inputs are used. -/
namespace A3.Alphabet

set_option maxHeartbeats 2200000
set_option linter.unnecessarySeqFocus false

/-- Coefficients of the antisymmetric part, with no factor of two. -/
def alt (x : Mat) (i j : Fin 9) : ℚ := x i j - x j i

/-- A letter and its three first partials, in the order u, v, w. -/
structure Jet where
  val : ℚ
  du : ℚ
  dv : ℚ
  dw : ℚ

def letter (u v w : ℚ) : Fin 9 → Jet
  | 0 => ⟨u, 1, 0, 0⟩
  | 1 => ⟨v, 0, 1, 0⟩
  | 2 => ⟨w, 0, 0, 1⟩
  | 3 => ⟨1-u, -1, 0, 0⟩
  | 4 => ⟨1-v, 0, -1, 0⟩
  | 5 => ⟨1-w, 0, 0, -1⟩
  | 6 => ⟨1-u*w, -w, 0, -u⟩
  | 7 => ⟨1-v*w, 0, -w, -v⟩
  | 8 => ⟨1-u-v+u*v*w, -1+v*w, -1+u*w, u*v⟩

inductive Plane where | uv | uw | vw

def minor (p : Plane) (x y : Jet) : ℚ :=
  match p with
  | .uv => x.du * y.dv - x.dv * y.du
  | .uw => x.du * y.dw - x.dw * y.du
  | .vw => x.dv * y.dw - x.dw * y.dv

def skipPair (L : Fin 9 → Jet) (i j k : Fin 9) : ℚ :=
  if k = i ∨ k = j then 1 else (L k).val

/-- Polynomial remaining after clearing the common denominator of
the logarithmic wedge of letters i and j. -/
def column (p : Plane) (u v w : ℚ) (i j : Fin 9) : ℚ :=
  let L := letter u v w
  let m := skipPair L i j
  minor p (L i) (L j) * (m 0 * m 1 * m 2 * m 3 * m 4 * m 5 * m 6 * m 7 * m 8)

/-- The numerator of a component of the logarithmic two-form.
The 36 summands run over pairs i < j in lexicographic order. -/
def numerator (x : Mat) (p : Plane) (u v w : ℚ) : ℚ :=
  column p u v w 0 1 * alt x 0 1 +
  column p u v w 0 2 * alt x 0 2 +
  column p u v w 0 3 * alt x 0 3 +
  column p u v w 0 4 * alt x 0 4 +
  column p u v w 0 5 * alt x 0 5 +
  column p u v w 0 6 * alt x 0 6 +
  column p u v w 0 7 * alt x 0 7 +
  column p u v w 0 8 * alt x 0 8 +
  column p u v w 1 2 * alt x 1 2 +
  column p u v w 1 3 * alt x 1 3 +
  column p u v w 1 4 * alt x 1 4 +
  column p u v w 1 5 * alt x 1 5 +
  column p u v w 1 6 * alt x 1 6 +
  column p u v w 1 7 * alt x 1 7 +
  column p u v w 1 8 * alt x 1 8 +
  column p u v w 2 3 * alt x 2 3 +
  column p u v w 2 4 * alt x 2 4 +
  column p u v w 2 5 * alt x 2 5 +
  column p u v w 2 6 * alt x 2 6 +
  column p u v w 2 7 * alt x 2 7 +
  column p u v w 2 8 * alt x 2 8 +
  column p u v w 3 4 * alt x 3 4 +
  column p u v w 3 5 * alt x 3 5 +
  column p u v w 3 6 * alt x 3 6 +
  column p u v w 3 7 * alt x 3 7 +
  column p u v w 3 8 * alt x 3 8 +
  column p u v w 4 5 * alt x 4 5 +
  column p u v w 4 6 * alt x 4 6 +
  column p u v w 4 7 * alt x 4 7 +
  column p u v w 4 8 * alt x 4 8 +
  column p u v w 5 6 * alt x 5 6 +
  column p u v w 5 7 * alt x 5 7 +
  column p u v w 5 8 * alt x 5 8 +
  column p u v w 6 7 * alt x 6 7 +
  column p u v w 6 8 * alt x 6 8 +
  column p u v w 7 8 * alt x 7 8

/-- Exact vanishing of all three numerator polynomials over the infinite
field ℚ. Points at which a letter vanishes are included after clearing
denominators. -/
def Wedge (x : Mat) : Prop :=
  ∀ (p : Plane) (u v w : ℚ), numerator x p u v w = 0

/-- Row-reduced constraints, with a different pivot pair in each equation. -/
structure Rows (x : Mat) : Prop where
  h00 : alt x 0 1 = 0
  h01 : alt x 0 2 = 0
  h02 : alt x 0 4 + alt x 5 8 + alt x 7 8 = 0
  h03 : alt x 0 5 = 0
  h04 : alt x 0 6 - alt x 2 6 - alt x 5 6 = 0
  h05 : alt x 0 7 = 0
  h06 : alt x 0 8 - alt x 5 8 - alt x 7 8 = 0
  h07 : alt x 1 2 = 0
  h08 : alt x 1 3 + alt x 5 8 + alt x 6 8 = 0
  h09 : alt x 1 5 = 0
  h10 : alt x 1 6 = 0
  h11 : alt x 1 7 - alt x 2 7 - alt x 5 7 = 0
  h12 : alt x 1 8 - alt x 5 8 - alt x 6 8 = 0
  h13 : alt x 2 3 = 0
  h14 : alt x 2 4 = 0
  h15 : alt x 2 8 = 0
  h16 : alt x 3 4 = 0
  h17 : alt x 3 5 - alt x 5 6 - alt x 5 8 = 0
  h18 : alt x 3 6 + alt x 5 6 - alt x 6 8 = 0
  h19 : alt x 3 7 = 0
  h20 : alt x 3 8 + alt x 5 8 + alt x 6 8 = 0
  h21 : alt x 4 5 - alt x 5 7 - alt x 5 8 = 0
  h22 : alt x 4 6 = 0
  h23 : alt x 4 7 + alt x 5 7 - alt x 7 8 = 0
  h24 : alt x 4 8 + alt x 5 8 + alt x 7 8 = 0
  h25 : alt x 6 7 = 0

private theorem col2 (p : Plane) (u v w : ℚ) :
    column p u v w 0 3 =
    0 := by
  cases p <;> simp [column, skipPair, minor, letter]

private theorem col10 (p : Plane) (u v w : ℚ) :
    column p u v w 1 4 =
    0 := by
  cases p <;> simp [column, skipPair, minor, letter]

private theorem col17 (p : Plane) (u v w : ℚ) :
    column p u v w 2 5 =
    0 := by
  cases p <;> simp [column, skipPair, minor, letter]

private theorem col18 (p : Plane) (u v w : ℚ) :
    column p u v w 2 6 =
    -column p u v w 0 6 := by
  cases p <;> simp [column, skipPair, minor, letter] <;> ring

private theorem col19 (p : Plane) (u v w : ℚ) :
    column p u v w 2 7 =
    -column p u v w 1 7 := by
  cases p <;> simp [column, skipPair, minor, letter] <;> ring

private theorem col30 (p : Plane) (u v w : ℚ) :
    column p u v w 5 6 =
    -column p u v w 0 6 - column p u v w 3 5 + column p u v w 3 6 := by
  cases p <;> simp [column, skipPair, minor, letter] <;> ring

private theorem col31 (p : Plane) (u v w : ℚ) :
    column p u v w 5 7 =
    -column p u v w 1 7 - column p u v w 4 5 + column p u v w 4 7 := by
  cases p <;> simp [column, skipPair, minor, letter] <;> ring

private theorem col32 (p : Plane) (u v w : ℚ) :
    column p u v w 5 8 =
    column p u v w 0 4 - column p u v w 0 8 + column p u v w 1 3 - column p u v w 1 8 - column p u v w 3 5 + column p u v w 3 8 - column p u v w 4 5 + column p u v w 4 8 := by
  cases p <;> simp [column, skipPair, minor, letter] <;> ring

private theorem col34 (p : Plane) (u v w : ℚ) :
    column p u v w 6 8 =
    column p u v w 1 3 - column p u v w 1 8 - column p u v w 3 6 + column p u v w 3 8 := by
  cases p <;> simp [column, skipPair, minor, letter] <;> ring

private theorem col35 (p : Plane) (u v w : ℚ) :
    column p u v w 7 8 =
    column p u v w 0 4 - column p u v w 0 8 - column p u v w 4 7 + column p u v w 4 8 := by
  cases p <;> simp [column, skipPair, minor, letter] <;> ring


/-- The ten nonpivot columns are fixed integer combinations of pivot
columns. Thus the 26 equations suffice identically, without any sample
or dimension assumptions. -/
theorem Rows.wedge {x : Mat} (h : Rows x) : Wedge x := by
  intro p u v w
  unfold numerator
  rw [col2, col10, col17, col18, col19, col30, col31, col32, col34, col35]
  linear_combination
    column p u v w 0 1 * h.h00 +
    column p u v w 0 2 * h.h01 +
    column p u v w 0 4 * h.h02 +
    column p u v w 0 5 * h.h03 +
    column p u v w 0 6 * h.h04 +
    column p u v w 0 7 * h.h05 +
    column p u v w 0 8 * h.h06 +
    column p u v w 1 2 * h.h07 +
    column p u v w 1 3 * h.h08 +
    column p u v w 1 5 * h.h09 +
    column p u v w 1 6 * h.h10 +
    column p u v w 1 7 * h.h11 +
    column p u v w 1 8 * h.h12 +
    column p u v w 2 3 * h.h13 +
    column p u v w 2 4 * h.h14 +
    column p u v w 2 8 * h.h15 +
    column p u v w 3 4 * h.h16 +
    column p u v w 3 5 * h.h17 +
    column p u v w 3 6 * h.h18 +
    column p u v w 3 7 * h.h19 +
    column p u v w 3 8 * h.h20 +
    column p u v w 4 5 * h.h21 +
    column p u v w 4 6 * h.h22 +
    column p u v w 4 7 * h.h23 +
    column p u v w 4 8 * h.h24 +
    column p u v w 6 7 * h.h25

/- Specialisations at integral points. The polynomial identity includes all points even if some original logarithms are singular. -/

private theorem sample0 {x : Mat} (h : Wedge x) :
    -2 * alt x 0 1 = 0 := by
  have H := h .uv 0 0 (-1)
  simp [numerator, column, skipPair, minor, letter, -mul_eq_zero, -neg_eq_zero] at H
  linear_combination H

private theorem sample1 {x : Mat} (h : Wedge x) :
    -4 * alt x 0 2 = 0 := by
  have H := h .uw 0 (-1) 0
  simp [numerator, column, skipPair, minor, letter, -mul_eq_zero, -neg_eq_zero] at H
  linear_combination H

private theorem sample2 {x : Mat} (h : Wedge x) :
    8 * alt x 0 5 = 0 := by
  have H := h .uw 0 (-1) 1
  simp [numerator, column, skipPair, minor, letter, -mul_eq_zero, -neg_eq_zero] at H
  linear_combination H

private theorem sample3 {x : Mat} (h : Wedge x) :
    8 * alt x 0 7 = 0 := by
  have H := h .uv 0 (-1) (-1)
  simp [numerator, column, skipPair, minor, letter, -mul_eq_zero, -neg_eq_zero] at H
  linear_combination H

private theorem sample4 {x : Mat} (h : Wedge x) :
    16 * alt x 3 4 = 0 := by
  have H := h .uv 1 1 (-1)
  simp [numerator, column, skipPair, minor, letter, -mul_eq_zero, -neg_eq_zero] at H
  linear_combination H

private theorem sample5 {x : Mat} (h : Wedge x) :
    -2 * alt x 2 3 = 0 := by
  have H := h .uw 1 (-1) 0
  simp [numerator, column, skipPair, minor, letter, -mul_eq_zero, -neg_eq_zero] at H
  linear_combination H

private theorem sample6 {x : Mat} (h : Wedge x) :
    -16 * alt x 3 7 = 0 := by
  have H := h .uv 1 (-1) (-1)
  simp [numerator, column, skipPair, minor, letter, -mul_eq_zero, -neg_eq_zero] at H
  linear_combination H

private theorem sample7 {x : Mat} (h : Wedge x) :
    -4 * alt x 1 2 = 0 := by
  have H := h .vw (-1) 0 0
  simp [numerator, column, skipPair, minor, letter, -mul_eq_zero, -neg_eq_zero] at H
  linear_combination H

private theorem sample8 {x : Mat} (h : Wedge x) :
    8 * alt x 1 5 = 0 := by
  have H := h .vw (-1) 0 1
  simp [numerator, column, skipPair, minor, letter, -mul_eq_zero, -neg_eq_zero] at H
  linear_combination H

private theorem sample9 {x : Mat} (h : Wedge x) :
    -8 * alt x 1 6 = 0 := by
  have H := h .uv (-1) 0 (-1)
  simp [numerator, column, skipPair, minor, letter, -mul_eq_zero, -neg_eq_zero] at H
  linear_combination H

private theorem sample10 {x : Mat} (h : Wedge x) :
    -2 * alt x 2 4 = 0 := by
  have H := h .vw (-1) 1 0
  simp [numerator, column, skipPair, minor, letter, -mul_eq_zero, -neg_eq_zero] at H
  linear_combination H

private theorem sample11 {x : Mat} (h : Wedge x) :
    16 * alt x 4 6 = 0 := by
  have H := h .uv (-1) 1 (-1)
  simp [numerator, column, skipPair, minor, letter, -mul_eq_zero, -neg_eq_zero] at H
  linear_combination H

private theorem sample12 {x : Mat} (h : Wedge x) :
    -16 * alt x 6 7 = 0 := by
  have H := h .uv (-1) (-1) (-1)
  simp [numerator, column, skipPair, minor, letter, -mul_eq_zero, -neg_eq_zero] at H
  linear_combination H

private theorem sample13 {x : Mat} (h : Wedge x) :
    4 * alt x 2 8 = 0 := by
  have H := h .uw (-1) 2 0
  simp [numerator, column, skipPair, minor, letter, -mul_eq_zero, -neg_eq_zero] at H
  linear_combination H

private theorem sample14 {x : Mat} (h : Wedge x) :
    64 * alt x 0 5 + 32 * alt x 3 5 - 32 * alt x 5 6 - 32 * alt x 5 8 = 0 := by
  have H := h .uw (-1) (-1) 1
  simp [numerator, column, skipPair, minor, letter, -mul_eq_zero, -neg_eq_zero] at H
  linear_combination H

private theorem sample15 {x : Mat} (h : Wedge x) :
    64 * alt x 1 5 + 32 * alt x 4 5 - 32 * alt x 5 7 - 32 * alt x 5 8 = 0 := by
  have H := h .vw (-1) (-1) 1
  simp [numerator, column, skipPair, minor, letter, -mul_eq_zero, -neg_eq_zero] at H
  linear_combination H

private theorem sample16 {x : Mat} (h : Wedge x) :
    24 * alt x 0 1 + 12 * alt x 0 4 + 48 * alt x 0 7 + 12 * alt x 0 8 = 0 := by
  have H := h .uv 0 (-1) (-2)
  simp [numerator, column, skipPair, minor, letter, -mul_eq_zero, -neg_eq_zero] at H
  linear_combination H

private theorem sample17 {x : Mat} (h : Wedge x) :
    24 * alt x 0 1 - 12 * alt x 1 3 - 48 * alt x 1 6 - 12 * alt x 1 8 = 0 := by
  have H := h .uv (-1) 0 (-2)
  simp [numerator, column, skipPair, minor, letter, -mul_eq_zero, -neg_eq_zero] at H
  linear_combination H

private theorem sample18 {x : Mat} (h : Wedge x) :
    108 * alt x 1 3 - 54 * alt x 3 4 - 216 * alt x 3 7 - 108 * alt x 3 8 = 0 := by
  have H := h .uv 1 (-1) (-2)
  simp [numerator, column, skipPair, minor, letter, -mul_eq_zero, -neg_eq_zero] at H
  linear_combination H

private theorem sample19 {x : Mat} (h : Wedge x) :
    -108 * alt x 0 4 - 54 * alt x 3 4 + 216 * alt x 4 6 + 108 * alt x 4 8 = 0 := by
  have H := h .uv (-1) 1 (-2)
  simp [numerator, column, skipPair, minor, letter, -mul_eq_zero, -neg_eq_zero] at H
  linear_combination H

private theorem sample20 {x : Mat} (h : Wedge x) :
    96 * alt x 2 3 - 48 * alt x 3 5 - 48 * alt x 3 6 - 192 * alt x 3 7 - 48 * alt x 3 8 = 0 := by
  have H := h .uw 1 (-2) (-1)
  simp [numerator, column, skipPair, minor, letter, -mul_eq_zero, -neg_eq_zero] at H
  linear_combination H

private theorem sample21 {x : Mat} (h : Wedge x) :
    96 * alt x 2 4 - 48 * alt x 4 5 - 192 * alt x 4 6 - 48 * alt x 4 7 - 48 * alt x 4 8 = 0 := by
  have H := h .vw (-2) 1 (-1)
  simp [numerator, column, skipPair, minor, letter, -mul_eq_zero, -neg_eq_zero] at H
  linear_combination H

private theorem sample22 {x : Mat} (h : Wedge x) :
    -48 * alt x 0 6 + 48 * alt x 2 6 - 24 * alt x 3 6 + 24 * alt x 5 6 - 96 * alt x 6 7 + 24 * alt x 6 8 = 0 := by
  have H := h .uw (-1) (-2) (-1)
  simp [numerator, column, skipPair, minor, letter, -mul_eq_zero, -neg_eq_zero] at H
  linear_combination H

private theorem sample23 {x : Mat} (h : Wedge x) :
    -48 * alt x 1 7 + 48 * alt x 2 7 - 24 * alt x 4 7 + 24 * alt x 5 7 + 96 * alt x 6 7 + 24 * alt x 7 8 = 0 := by
  have H := h .vw (-2) (-1) (-1)
  simp [numerator, column, skipPair, minor, letter, -mul_eq_zero, -neg_eq_zero] at H
  linear_combination H

private theorem sample24 {x : Mat} (h : Wedge x) :
    216 * alt x 0 8 - 324 * alt x 1 8 + 108 * alt x 3 8 - 216 * alt x 4 8 + 432 * alt x 6 8 - 432 * alt x 7 8 = 0 := by
  have H := h .uv (-1) (-2) (-2)
  simp [numerator, column, skipPair, minor, letter, -mul_eq_zero, -neg_eq_zero] at H
  linear_combination H

private theorem sample25 {x : Mat} (h : Wedge x) :
    432 * alt x 0 8 - 324 * alt x 2 8 + 216 * alt x 3 8 - 216 * alt x 5 8 + 216 * alt x 6 8 - 432 * alt x 7 8 = 0 := by
  have H := h .uw (-1) (-2) (-2)
  simp [numerator, column, skipPair, minor, letter, -mul_eq_zero, -neg_eq_zero] at H
  linear_combination H

/-- These 26 exact specialisations imply all rows by linear
combinations. Their sufficiency is proved separately above. -/
theorem Wedge.rows {x : Mat} (h : Wedge x) : Rows x where
  h00 := by linear_combination -1/2 * (sample0 h)
  h01 := by linear_combination -1/4 * (sample1 h)
  h02 := by linear_combination 3/4 * (sample0 h) - 3/4 * (sample3 h) - 1/128 * (sample4 h) + 3/32 * (sample6 h) + 3/8 * (sample9 h) - 1/16 * (sample11 h) - 3/8 * (sample13 h) + 1/8 * (sample16 h) - 1/16 * (sample17 h) - 1/144 * (sample18 h) + 1/216 * (sample19 h) + 1/432 * (sample24 h) - 1/216 * (sample25 h)
  h03 := by linear_combination 1/8 * (sample2 h)
  h04 := by linear_combination -1/4 * (sample0 h) - 1/8 * (sample2 h) - 1/4 * (sample3 h) - 1/128 * (sample4 h) + 1/2 * (sample5 h) - 1/32 * (sample6 h) + 3/8 * (sample9 h) - 1/16 * (sample11 h) + 1/8 * (sample12 h) - 3/16 * (sample13 h) + 1/64 * (sample14 h) + 1/24 * (sample16 h) - 1/16 * (sample17 h) - 1/144 * (sample18 h) + 1/216 * (sample19 h) + 1/96 * (sample20 h) - 1/48 * (sample22 h) + 1/432 * (sample24 h) - 1/432 * (sample25 h)
  h05 := by linear_combination 1/8 * (sample3 h)
  h06 := by linear_combination 1/4 * (sample0 h) + 1/4 * (sample3 h) + 1/128 * (sample4 h) - 3/32 * (sample6 h) - 3/8 * (sample9 h) + 1/16 * (sample11 h) + 3/8 * (sample13 h) - 1/24 * (sample16 h) + 1/16 * (sample17 h) + 1/144 * (sample18 h) - 1/216 * (sample19 h) - 1/432 * (sample24 h) + 1/216 * (sample25 h)
  h07 := by linear_combination -1/4 * (sample7 h)
  h08 := by linear_combination -1/2 * (sample0 h) - 1/2 * (sample3 h) + 1/64 * (sample4 h) + 1/16 * (sample6 h) + 3/4 * (sample9 h) - 1/8 * (sample11 h) - 3/8 * (sample13 h) + 1/12 * (sample16 h) - 1/8 * (sample17 h) - 1/216 * (sample18 h) + 1/108 * (sample19 h) + 1/216 * (sample24 h) - 1/216 * (sample25 h)
  h09 := by linear_combination 1/8 * (sample8 h)
  h10 := by linear_combination -1/8 * (sample9 h)
  h11 := by linear_combination 3/8 * (sample0 h) - 3/8 * (sample3 h) + 3/256 * (sample4 h) + 3/64 * (sample6 h) - 1/8 * (sample8 h) + 3/16 * (sample9 h) + 1/2 * (sample10 h) + 1/32 * (sample11 h) - 1/8 * (sample12 h) - 3/16 * (sample13 h) + 1/64 * (sample15 h) + 1/16 * (sample16 h) - 1/32 * (sample17 h) - 1/288 * (sample18 h) + 1/144 * (sample19 h) + 1/96 * (sample21 h) - 1/48 * (sample23 h) + 1/864 * (sample24 h) - 1/432 * (sample25 h)
  h12 := by linear_combination -1/2 * (sample0 h) + 1/2 * (sample3 h) - 1/64 * (sample4 h) - 1/16 * (sample6 h) - 1/4 * (sample9 h) + 1/8 * (sample11 h) + 3/8 * (sample13 h) - 1/12 * (sample16 h) + 1/24 * (sample17 h) + 1/216 * (sample18 h) - 1/108 * (sample19 h) - 1/216 * (sample24 h) + 1/216 * (sample25 h)
  h13 := by linear_combination -1/2 * (sample5 h)
  h14 := by linear_combination -1/2 * (sample10 h)
  h15 := by linear_combination 1/4 * (sample13 h)
  h16 := by linear_combination 1/16 * (sample4 h)
  h17 := by linear_combination -1/4 * (sample2 h) + 1/32 * (sample14 h)
  h18 := by linear_combination 1/2 * (sample0 h) + 1/4 * (sample2 h) + 1/2 * (sample3 h) + 1/64 * (sample4 h) - (sample5 h) + 1/16 * (sample6 h) - 3/4 * (sample9 h) + 1/8 * (sample11 h) + 3/8 * (sample13 h) - 1/32 * (sample14 h) - 1/12 * (sample16 h) + 1/8 * (sample17 h) + 1/72 * (sample18 h) - 1/108 * (sample19 h) - 1/48 * (sample20 h) - 1/216 * (sample24 h) + 1/216 * (sample25 h)
  h19 := by linear_combination -1/16 * (sample6 h)
  h20 := by linear_combination -1/2 * (sample0 h) - 1/2 * (sample3 h) - 1/64 * (sample4 h) + 3/16 * (sample6 h) + 3/4 * (sample9 h) - 1/8 * (sample11 h) - 3/8 * (sample13 h) + 1/12 * (sample16 h) - 1/8 * (sample17 h) - 1/72 * (sample18 h) + 1/108 * (sample19 h) + 1/216 * (sample24 h) - 1/216 * (sample25 h)
  h21 := by linear_combination -1/4 * (sample8 h) + 1/32 * (sample15 h)
  h22 := by linear_combination 1/16 * (sample11 h)
  h23 := by linear_combination -3/4 * (sample0 h) + 3/4 * (sample3 h) - 3/128 * (sample4 h) - 3/32 * (sample6 h) + 1/4 * (sample8 h) - 3/8 * (sample9 h) - (sample10 h) - 1/16 * (sample11 h) + 3/8 * (sample13 h) - 1/32 * (sample15 h) - 1/8 * (sample16 h) + 1/16 * (sample17 h) + 1/144 * (sample18 h) - 1/72 * (sample19 h) - 1/48 * (sample21 h) - 1/432 * (sample24 h) + 1/216 * (sample25 h)
  h24 := by linear_combination 3/4 * (sample0 h) - 3/4 * (sample3 h) + 3/128 * (sample4 h) + 3/32 * (sample6 h) + 3/8 * (sample9 h) - 3/16 * (sample11 h) - 3/8 * (sample13 h) + 1/8 * (sample16 h) - 1/16 * (sample17 h) - 1/144 * (sample18 h) + 1/72 * (sample19 h) + 1/432 * (sample24 h) - 1/216 * (sample25 h)
  h25 := by linear_combination -1/16 * (sample12 h)

end A3.Alphabet
