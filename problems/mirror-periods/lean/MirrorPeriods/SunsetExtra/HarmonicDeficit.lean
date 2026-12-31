module

public import MirrorPeriods.SunsetExtra.HarmonicBounds

/-!
# A weighted four-step bound and a uniform positive gap
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open MeasureTheory Filter
open scoped Topology

open Finset
variable {m n : ℕ} {x : ℝ} {L : ℕ → ℝ}

private def deficit (m : ℕ) := max 0 ((2*hNumber m-3) * domb m)

private def tailPotential (m : ℕ) := 44/21 * central m * (2*hNumber m+1)

def primaryGap (n : ℕ) (L : ℕ → ℝ) (m : ℕ) :=
  L 1 * moment n m - ambientCoeff n m 1

private theorem hNumber_lower (hm : 6 ≤ m) : 0 ≤ 2*hNumber m-3 := by
  have h : hNumber 2 ≤ hNumber m :=
    sum_le_sum_of_subset_of_nonneg (range_mono (show 2 ≤ m by omega)) (by intros; positivity)
  norm_num [hNumber,sum_range_succ] at h
  unfold hNumber; linarith

private theorem central_remainder (m : ℕ) :
    central (m+1) * ((m:ℝ)+1)⁻¹ ≤ 2 * (central m - central (m+1)) := by
  rw [central_diff]
  apply (mul_le_mul_of_nonneg_right (central_decr m) (by positivity : 0 ≤ ((m:ℝ)+1)⁻¹)).trans
  exact le_of_eq (by field_simp)

private theorem deficit_le (hm : 6 ≤ m) :
    deficit m + tailPotential (m+1) ≤ tailPotential m := by
  have h := hNumber_lower hm
  rw [deficit,max_eq_right (mul_nonneg h (domb_nn _)),tailPotential,tailPotential,hNumber_succ]
  linarith only [mul_le_mul_of_nonneg_left (domb_tail_bound m hm) h,central_remainder m]

private theorem potential_nn (m : ℕ) : 0 ≤ tailPotential m := by
  have h := central_nn m
  have h' := hNumber_nn m
  unfold tailPotential; positivity

private theorem deficit_six :
    ∑ m ∈ range 6, deficit m + tailPotential 6 ≤ 47/16 := by
  norm_num [deficit,tailPotential,hNumber,domb,row,central,sum_range_succ,Nat.choose]

private theorem deficit_tail (hm : 6 ≤ m) :
    (∑ i ∈ range m, deficit i) + tailPotential m ≤ 47/16 := by
  induction m, hm using Nat.le_induction with
  | base => exact deficit_six
  | succ m hm ih =>
    rw [sum_range_succ,add_assoc]
    exact (add_le_add le_rfl (deficit_le hm)).trans ih

private theorem weighted_deficit (hn : 4 ≤ n) (m : ℕ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    (2*hNumber m-3) * (moment n m * x^m) ≤ deficit m := by
  rcases le_total 0 (2*hNumber m-3) with h|h
  · apply le_trans _ (le_max_right _ _)
    apply mul_le_mul_of_nonneg_left _ h
    exact (mul_le_of_le_one_right (moment_nn _ _) (pow_le_one₀ hx hx')).trans (moment_domb hn m)
  exact (mul_nonpos_of_nonpos_of_nonneg h (mul_nonneg (moment_nn _ _) (pow_nonneg hx _))).trans
    (le_max_left _ _)

private theorem primaryGap_lower (hn : 4 ≤ n) (hL : 3 * harmonicScale n ≤ L 1)
    (m : ℕ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ primaryGap n L m * x^m + harmonicScale n * deficit m := by
  have hl := mul_le_mul_of_nonneg_right hL (moment_nn n m)
  have hu := ambientCoeff_one_upper hn m
  have hb := mul_le_mul_of_nonneg_left (weighted_deficit hn m hx hx') (harmonicScale_pos hn).le
  unfold primaryGap
  linarith only [hb,mul_le_mul_of_nonneg_right hl (pow_nonneg hx m),
    mul_le_mul_of_nonneg_right hu (pow_nonneg hx m)]

theorem primaryGap_partial (hn : 4 ≤ n) (hL : 3 * harmonicScale n ≤ L 1)
    (hm : 6 ≤ m) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    harmonicScale n / 16 ≤ ∑ i ∈ range m, primaryGap n L i * x^i := by
  have hsum := Finset.single_le_sum (s := range m)
    (fun i _ => primaryGap_lower hn hL i hx hx') (mem_range.mpr (by omega : 0<m))
  have hd : deficit 0 = 0 := by simp [deficit,domb,central,row]
  have h₀ : primaryGap n L 0 = L 1 := by
    rw [primaryGap,ambientCoeff_base (by omega : 1 ≤ n)]; simp [moment]
  rw [sum_add_distrib,← mul_sum,hd,mul_zero,add_zero,h₀,pow_zero,mul_one] at hsum
  linarith only [hsum,hL,mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right
    (potential_nn m)).trans (deficit_tail hm)) (harmonicScale_pos hn).le]

end MirrorPeriods.Sunset
