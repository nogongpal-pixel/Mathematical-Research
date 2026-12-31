module

public import MirrorPeriods.AdolphsonSperber
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The single-variable factors in Adolphson–Sperber, Theorem 4.11
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.AS

open MirrorPeriods.Lattice Variables Rows

/-- Falling product when the index is negative and reciprocal rising product otherwise. -/
def bracket (r : ℤ) (w : ℚ) : ℚ :=
  if r < 0 then ∏ t ∈ range (-r).toNat, (w-t)
  else ∏ t ∈ range r.toNat, (w+(t+1:ℚ))⁻¹

/-- The degree s-1 elementary symmetric function of the s falling factors. -/
def omission (s : ℕ) (w : ℚ) : ℚ :=
  ∑ t ∈ range s, ∏ j ∈ (range s).erase t, (w-j)

/-- The regular term at the distinguished index, including the zero-index case. -/
def insertion (r : ℤ) (w : ℚ) : ℚ :=
  if r < 0 then omission (-r).toNat w
  else -(bracket r w * ∑ t ∈ range r.toNat, (w+(t+1:ℚ))⁻¹)

/-- The insertion is the derivative, including at zeros of a falling product.
No division by a vanishing falling factor is used. -/
theorem bracket_deriv (r : ℤ) (w : ℚ)
    (h : ∀ t ∈ range r.toNat, w + (t+1:ℚ) ≠ 0) :
    HasDerivAt (bracket r) (insertion r w) w := by
  unfold insertion bracket
  by_cases hr : r < 0
  · simp only [ite_eq_left hr,omission]
    simpa only [smul_eq_mul,mul_one] using HasDerivAt.fun_finsetProd
      (u := range (-r).toNat) (f := fun (t : ℕ) (x : ℚ) => x-t) (f' := fun _ => (1:ℚ))
      (fun t _ => (hasDerivAt_id' w).sub_const (t:ℚ))
  simp only [ite_eq_right hr]
  have hh := HasDerivAt.fun_finsetProd (u := range r.toNat)
    (f := fun (t : ℕ) (x : ℚ) => (x+(t+1:ℚ))⁻¹)
    (f' := fun t => -1 / (w+(t+1:ℚ))^2)
    (fun t ht => HasDerivAt.fun_inv ((hasDerivAt_id' w).add_const (t+1:ℚ)) (h t ht))
  convert hh using 1
  rw [mul_sum,← sum_neg_distrib]
  refine sum_congr rfl fun t ht => ?_
  rw [← prod_erase_mul _ _ ht,smul_eq_mul]
  simp only [neg_div,one_div,mul_inv_rev,pow_two,mul_neg,mul_assoc]

theorem negative_product (s : ℕ) :
    ∏ t ∈ range s, (-1 - (t:ℚ)) = (-1:ℚ)^s * s.factorial := by
  have h (t : ℕ) : -1 - (t:ℚ) = (-1) * (↑(t+1:ℕ):ℚ) := by push_cast; ring
  simp only [h,prod_mul_distrib,prod_const,card_range,← Nat.cast_prod,
    ← Nat.factorial_eq_prod_range_add_one]

theorem bracket_base (s : ℕ) : bracket (-(s:ℤ)) (-1) = (-1:ℚ)^s * s.factorial := by
  rcases s.eq_zero_or_pos with rfl|hs
  · simp [bracket]
  simpa [bracket,hs] using negative_product s

theorem bracket_nonneg (s : ℕ) : bracket s 0 = (s.factorial:ℚ)⁻¹ := by
  rw [Nat.factorial_eq_prod_range_add_one,Nat.cast_prod]
  simp [bracket]

theorem insertion_nonneg (s : ℕ) : insertion s 0 = -(bracket s 0 * harmonic s) := by
  simp [insertion,harmonic]

theorem omission_base (s : ℕ) :
    omission s (-1) = -(((-1:ℚ)^s * s.factorial) * harmonic s) := by
  rw [omission,← negative_product,harmonic,mul_sum,← sum_neg_distrib]
  refine sum_congr rfl fun t ht => ?_
  rw [← prod_erase_mul _ _ ht]
  have h : (-1 - (t:ℚ)) = -(↑(t+1:ℕ):ℚ) := by push_cast; ring
  rw [h,mul_assoc,neg_mul,mul_inv_cancel₀ (by positivity)]
  ring

theorem insertion_base (s : ℕ) :
    insertion (-(s:ℤ)) (-1) = -(bracket (-(s:ℤ)) (-1) * harmonic s) := by
  rcases s.eq_zero_or_pos with rfl|hs
  · simp [insertion]
  simp [insertion,hs,omission_base,bracket_base]

theorem omission_negative (s : ℕ) : omission (s+1) 0 = (-1:ℚ)^s * s.factorial := by
  have hr : (range (s+1)).erase 0 = Ico 1 (s+1) := by
    ext i
    simp only [mem_erase,mem_range,mem_Ico]
    omega
  rw [omission,sum_eq_single_of_mem 0 (by simp),hr,prod_Ico_eq_prod_range,
    Nat.add_sub_cancel,← negative_product]
  · refine prod_congr rfl (fun i _ => ?_)
    push_cast
    ring
  intro i _ hi
  exact prod_eq_zero (mem_erase.mpr ⟨hi.symm,by simp⟩) (by simp)

theorem insertion_negative {r : ℤ} (hr : r < 0) :
    insertion r 0 = (-1:ℚ)^((-r).toNat-1) * ((-r).toNat-1).factorial := by
  rw [insertion,ite_eq_left hr]
  simpa only [show (-r).toNat-1+1 = (-r).toNat by omega] using omission_negative ((-r).toNat-1)

theorem bracket_negative {r : ℤ} (hr : r < 0) : bracket r 0 = 0 := by
  rw [bracket,ite_eq_left hr]
  exact prod_eq_zero (mem_range.mpr (show 0 < (-r).toNat by omega)) (by simp)

theorem bracket_at_zero {r : ℤ} (hr : 0 ≤ r) :
    bracket r 0 = ((r.toNat.factorial):ℚ)⁻¹ := by
  simpa only [Int.toNat_of_nonneg hr] using bracket_nonneg r.toNat

theorem insertion_at_zero {r : ℤ} (hr : 0 ≤ r) :
    insertion r 0 = -(bracket r 0 * harmonic r.toNat) := by
  simpa only [Int.toNat_of_nonneg hr] using insertion_nonneg r.toNat

theorem insertion_at_base {r : ℤ} (hr : r ≤ 0) :
    insertion r (-1) = -(bracket r (-1) * harmonic (-r).toNat) := by
  simpa only [Int.toNat_of_nonneg (neg_nonneg.mpr hr),neg_neg] using insertion_base (-r).toNat

end MirrorPeriods.AS
