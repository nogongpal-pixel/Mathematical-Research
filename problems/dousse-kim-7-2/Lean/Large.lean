import QProof.TailLarge
import DK72.TailMain
import DKFourier
import PhaseLower
import Outer
import Mathlib.Analysis.Real.Pi.Bounds

/-!
Central concavity for 7 ≤ m ≤ n and n ≥ 100.
The two arcs are bounded with the same positive normalization.
The phase restriction and the conversions from rational bounds
to the real integral estimates are proved here.
-/
namespace DK72
open Real MeasureTheory Set QProof.Tail
noncomputable section

private theorem phase_window {m n : ℕ} (hmn : m ≤ n) (hn : 100 ≤ n)
    {θ : ℝ} (ht : 0 ≤ θ) (hb : θ ≤ ((l₂ m:ℝ)/2)/(n:ℝ)) :
    ((m:ℝ)+n)*θ < 2*π ∧ (m:ℝ)*θ < π := by
  have hn' : (100:ℝ) ≤ n := by exact_mod_cast hn
  have ht' := (le_div_iff₀ (show (0:ℝ)<n by linarith only [hn'])).mp hb
  by_cases hl : m ≤ 12
  · have hm' : (m:ℝ) ≤ 12 := by exact_mod_cast hl
    norm_num [l₂, hl] at ht'
    constructor <;> linarith only [ht', Real.pi_gt_d2, mul_le_mul_of_nonneg_right hm' ht,
      mul_le_mul_of_nonneg_right hn' ht]
  norm_num [l₂, hl] at ht'
  have hm' : (m:ℝ) ≤ n := by exact_mod_cast hmn
  constructor <;> linarith only [ht', Real.pi_gt_three, mul_le_mul_of_nonneg_right hm' ht]

private theorem scaled_tail {m n : ℕ} (hm : 7 ≤ m) (hmn : m ≤ n) (hn : 100 ≤ n) :
    (m:ℝ)*√m * (V m n : ℝ) < 2 := by
  have ht : (m:ℝ)^3 * (V m n : ℝ)^2 < 4 := by
    exact_mod_cast full_tail_bound m n hm hmn hn
  have he : ((m:ℝ)*√m * (V m n : ℝ))^2 = (m:ℝ)^3 * (V m n : ℝ)^2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  rw [← he] at ht
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by norm_num; exact ht)

private theorem main_arc {m n d : ℕ} (hm : 7 ≤ m) (hn : 100 ≤ n) (hmn : m ≤ n)
    (hd : m*n < 2*d) (hd' : 2*d < m*n+m) :
    5/2 * projection (box m n) d 0 ≤
     (n:ℝ)^3*m*√m * (∫ θ in (0:ℝ)..((l₂ m:ℝ)/2)/(n:ℝ),
         4*sin (θ/2)^2 * projection (box m n) d θ) := by
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hn' : 100 ≤ (n:ℝ) := by exact_mod_cast hn
  have hL : (3:ℝ) ≤ (l₂ m:ℝ)/2 := by unfold l₂; split <;> norm_num
  refine main_integral_lower hm' hn' hL (projection_continuous (box m n) d)
    (at_zero m n d (by omega)) ?_ ?_
  · exact fun θ hθ =>
      have hw := phase_window hmn hn hθ.1 hθ.2
      box_nonneg hmn hd.le hd'.le hθ.1 hw.1 hw.2
  intro θ hθ
  have hnr : 0 < (n:ℝ) := by linarith only [hn']
  have hsq := one_le_sqrt.mpr hm'
  have ht : 5/(2*(n:ℝ)*√m) ≤ ((l₂ m:ℝ)/2)/(n:ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hnr]
    linarith only [hnr, le_mul_of_one_le_right hnr.le hsq,
      mul_le_mul_of_nonneg_right hL (show 0 ≤ (n:ℝ)*√m by positivity)]
  have hw := phase_window hmn hn hθ.1 (hθ.2.trans ht)
  exact box_lower hmn hn hd.le hd'.le hθ.1 hw.1 hw.2

private theorem combine_arc {A B X m n v : ℝ} (hm : 0 < m) (hn : 0 < n)
    (hx : 0 < X) (ha : 5/2*X ≤ n^3*m*√m*A) (hb : n^3*|B| ≤ X*v)
    (ht : m*√m*v < 2) : 0 < A+B := by
  have htail := mul_le_mul_of_nonneg_left hb (show 0 ≤ m*√m by positivity)
  have hbound := mul_lt_mul_of_pos_left ht hx
  have hsign := mul_le_mul_of_nonneg_left (neg_le_abs B)
    (show 0 ≤ n^3*m*√m by positivity)
  refine pos_of_mul_pos_right (a := n^3*m*√m) ?_ (by positivity)
  linarith only [hx, ha, htail, hbound, hsign]

/-- Fourier central concavity for every rectangle in the large range. -/
theorem large_central (m n : ℕ) (hm : 7 ≤ m) (hn : 100 ≤ n) (hmn : m ≤ n) :
    Central m n := by
  intro d hd hd'
  have md : 0 < d := by omega
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hmain := main_arc hm hn hmn hd hd'
  have hs := scaled_tail hm hmn hn
  have hp := at_zero m n d (by omega)
  have hpos := combine_arc hm' hn' hp hmain (outer m n d hn) hs
  have hcont : Continuous (fun θ : ℝ => 4*sin (θ/2)^2 * projection (box m n) d θ) :=
    by have := projection_continuous (box m n) d
       fun_prop
  rw [intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)] at hpos
  unfold projection at hpos
  rw [fourier_extraction m n d md] at hpos
  have hcoef := pos_of_mul_pos_right hpos Real.pi_pos.le
  exact_mod_cast (show (F m n (d-1) : ℝ) + F m n (d+1) ≤ 2 * F m n d by
    linarith only [hcoef])

end
end DK72
