module

public import MirrorPeriods.Moments.Differences
public import MirrorPeriods.Moments.Spectral

/-!
# An interlacing product has Hausdorff coefficients
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Moments

open PowerSeries

def shift (q : ℝ) (w : ℕ → ℝ) (j : ℕ) := q^j * (1-(1-q)*w j)

def ladder (q : ℝ) (w : ℕ → ℝ) (n : ℕ) : PS :=
  ∏ j ∈ range n, link (shift q w j) (q^j)

def traceSeries (q : ℝ) (w : ℕ → ℝ) (n : ℕ) : PS :=
  ∑ j ∈ range n, (geo (q^j) - geo (shift q w j))

variable {q t a b : ℝ} {w : ℕ → ℝ} {n j : ℕ}

theorem shift_bounds (hq : Inside q) (hw : 0 ≤ w j ∧ w j ≤ 1) :
    q^(j+1) ≤ shift q w j ∧ shift q w j ≤ q^j := by
  rw [shift, pow_succ]
  exact ⟨mul_le_mul_of_nonneg_left (le_sub_comm.mpr (mul_le_of_le_one_right hq.sub.le hw.2))
    (pow_pos hq.pos _).le, mul_le_of_le_one_right (pow_pos hq.pos _).le
    (sub_le_self _ (mul_nonneg hq.sub.le hw.1))⟩

theorem line_linear {r s : ℝ} (he : r+s = 1) (ha : r*t + s*b = a) :
    line a = C r * line t + C s * line b := by
  have h1 := congrArg (C (R := ℝ)) he
  rw [map_add, map_one] at h1
  rw [line, ← h1, ← ha, map_add, map_mul, map_mul, line, line]
  ring

theorem split_link (a : ℝ) (ht : t < b) :
    geo t * link a b = C ((b-a)/(b-t)) * geo b + C ((a-t)/(b-t)) * geo t := by
  have he : (b-a)/(b-t) + (a-t)/(b-t) = 1 := by
    rw [← add_div, sub_add_sub_cancel, div_self (sub_ne_zero.mpr ht.ne')]
  have ha : (b-a)/(b-t)*t + (a-t)/(b-t)*b = a := by
    field_simp [sub_ne_zero.mpr ht.ne']
    ring
  rw [link, line_linear he ha, add_mul, mul_add, mul_assoc _ (line b), line_geo, mul_one]
  rw [← mul_assoc, mul_comm (geo t), mul_assoc _ (line t), line_geo, mul_one, mul_comm (geo t)]

@[simp] theorem ladder_const (q : ℝ) (w : ℕ → ℝ) (n : ℕ) :
    constantCoeff (ladder q w n) = 1 := by simp [ladder]

theorem ladder_θ (q : ℝ) (w : ℕ → ℝ) (n : ℕ) :
    θ (ladder q w n) = traceSeries q w n * ladder q w n := by
  induction n with
  | zero => simp [ladder, traceSeries, θ_one]
  | succ n ih =>
    simp only [ladder, traceSeries, prod_range_succ, sum_range_succ, θ_mul, θ_link] at ih ⊢
    rw [ih]
    ring

theorem ladder_geo (hq : Inside q) (hw : ∀ i < n, 0 ≤ w i ∧ w i ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ q^n) : Hausdorff (geo t * ladder q w n) := by
  induction n generalizing t with
  | zero => simpa [ladder] using hausdorff_geo ht (ht'.trans_eq (pow_zero q))
  | succ n ih =>
    have hs := shift_bounds hq (hw n (Nat.lt_succ_self n))
    have hl := ht'.trans_lt (pow_right_strictAnti₀ hq.pos hq.lt (Nat.lt_succ_self n))
    have hi := fun {t : ℝ} => ih (t := t) (fun i h => hw i (Nat.lt_succ_of_lt h))
    rw [ladder, prod_range_succ, mul_comm _ (link _ _), ← mul_assoc, split_link _ hl, add_mul,
      mul_assoc, mul_assoc]
    exact (hi (pow_pos hq.pos _).le le_rfl).linear (hi ht hl.le)
      (div_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hl.le))
      (div_nonneg (sub_nonneg.mpr (ht'.trans hs.1)) (sub_nonneg.mpr hl.le))

theorem ladder_hausdorff (hq : Inside q) (hw : ∀ i < n, 0 ≤ w i ∧ w i ≤ 1) :
    Hausdorff (ladder q w n) := by
  simpa [geo_zero] using ladder_geo hq hw le_rfl (pow_nonneg hq.pos.le n)

end MirrorPeriods.Moments
