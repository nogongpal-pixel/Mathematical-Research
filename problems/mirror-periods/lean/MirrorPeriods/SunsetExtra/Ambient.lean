module

public import MirrorPeriods.SunsetExtra.Multinomial
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Ambient sunset coefficients in the permutation-invariant square-free algebra
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open Finset PowerSeries Filter
open scoped Topology
open MeasureTheory


/-- Harmonic numbers, including the zero-th one. -/
def hNumber (m : ℕ) : ℝ := ∑ i ∈ range m, ((i:ℝ)+1)⁻¹

@[simp] theorem hNumber_zero : hNumber 0 = 0 := by
  simp [hNumber]

theorem hNumber_succ (m : ℕ) : hNumber (m+1) = hNumber m + ((m:ℝ)+1)⁻¹ :=
  Finset.sum_range_succ _ _

theorem hNumber_nn (m : ℕ) : 0 ≤ hNumber m :=
  sum_nonneg fun i _ => by positivity

theorem hNumber_le (m : ℕ) : hNumber m ≤ m := by
  refine le_trans (sum_le_sum (g := fun _ => (1:ℝ)) (fun i _ => ?_)) (by simp)
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))

def rising (m : ℕ) : PowerSeries ℝ :=
  ∏ i ∈ range m, (1 + C (((i:ℝ)+1)⁻¹) * X)

@[simp] theorem rising_zero : rising 0 = 1 := by
  simp [rising]

theorem rising_succ (m : ℕ) : rising (m+1) =
    rising m * (1 + C (((m:ℝ)+1)⁻¹) * X) := prod_range_succ _ _

@[simp] theorem rising_const (m : ℕ) : constantCoeff (rising m) = 1 := by
  simp [rising]

theorem ps_coeff_mul {R : Type*} [Semiring R] (a b : PowerSeries R) (j : ℕ) :
    coeff j (a*b) = ∑ i ∈ range (j+1), coeff i a * coeff (j-i) b := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i k => coeff i a * coeff k b)]

theorem ps_coeff_one_mul {R : Type*} [Semiring R] (a b : PowerSeries R) :
    coeff 1 (a*b) = constantCoeff a * coeff 1 b + coeff 1 a * constantCoeff b := by
  simp [ps_coeff_mul, sum_range_succ, coeff_zero_eq_constantCoeff_apply]

theorem rising_linear (m : ℕ) : coeff 1 (rising m) = hNumber m := by
  induction m with
  | zero => simp
  | succ m ih =>
  simp [rising_succ, ps_coeff_one_mul, ih, hNumber_succ, add_comm]

def hWord {n : ℕ} (j : ℕ) (d : Fin n → ℕ) : ℝ :=
  ∏ i, if i.val < j then hNumber (d i) else 1

/-- By permutation invariance it suffices to take the first j indices in
the square-free monomial. -/
def weightedMoment (n m j : ℕ) : ℝ :=
  ∑ d ∈ (univ : Finset (Fin n)).piAntidiag m, kernel m d * hWord j d

def besselFactor (j : ℕ) : ℝ := (-2)^j / (j.factorial:ℝ)

def harmonicBlock (n m : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun j => if j ≤ n then besselFactor j * weightedMoment n m j else 0

def ambientSeries (n m : ℕ) := (rising m)^2 * harmonicBlock n m

def ambientCoeff (n m j : ℕ) : ℝ := coeff j (ambientSeries n m)

def ambient (n j : ℕ) (z : ℂ) := ∑' m, (ambientCoeff n m j:ℂ) * z^m

@[simp] theorem hWord_zero {n : ℕ} (d : Fin n → ℕ) : hWord 0 d = 1 := by
  simp [hWord]

@[simp] theorem weightedMoment_zero (n m : ℕ) : weightedMoment n m 0 = moment n m := by
  simp [weightedMoment, moment_eq_kernel]

@[simp] theorem besselFactor_zero : besselFactor 0 = 1 := by
  simp [besselFactor]

theorem harmonicBlock_coeff {n j : ℕ} (hj : j ≤ n) (m : ℕ) :
    coeff j (harmonicBlock n m) = besselFactor j * weightedMoment n m j := by
  simp [harmonicBlock, hj]

@[simp] theorem harmonicBlock_const (n m : ℕ) :
    constantCoeff (harmonicBlock n m) = moment n m := by
  simp [harmonicBlock]

@[simp] theorem ambientCoeff_zero (n m : ℕ) : ambientCoeff n m 0 = moment n m := by
  simp [ambientCoeff, ambientSeries, coeff_zero_eq_constantCoeff_apply]

theorem weightedMoment_base {n j : ℕ} (hj : j ≤ n) (hp : 0 < j) :
    weightedMoment n 0 j = 0 := by
  have hw : hWord j (0 : Fin n → ℕ) = 0 := by
    refine prod_eq_zero (mem_univ (⟨0, hp.trans_le hj⟩ : Fin n)) ?_
    simp [hp]
  simp [weightedMoment, hw]

theorem ambientCoeff_base {n j : ℕ} (hj : j ≤ n) :
    ambientCoeff n 0 j = if j = 0 then 1 else 0 := by
  by_cases h : j = 0
  · simp [h, moment]
  simp [ambientCoeff, ambientSeries, harmonicBlock_coeff hj,
    weightedMoment_base hj (Nat.pos_of_ne_zero h), h]

theorem ambientCoeff_linear {n : ℕ} (hn : 0 < n) (m : ℕ) :
    ambientCoeff n m 1 = 2 * hNumber m * moment n m - 2 * weightedMoment n m 1 := by
  rw [ambientCoeff, ambientSeries, ps_coeff_one_mul, harmonicBlock_coeff hn, harmonicBlock_const,
    sq, ps_coeff_one_mul]
  simp [rising_linear, besselFactor]
  ring

end MirrorPeriods.Sunset