import Phase
import Amplitude
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace DK72.Phase
open Polynomial Finset Real
noncomputable section

variable {m n d k : ℕ} {θ : ℝ}

theorem cos_lower (hmn : m ≤ n) (hn : 100 ≤ n) (hd : m*n ≤ 2*d) (hd' : 2*d ≤ m*n+m)
    (ht : 0 ≤ θ) (hk : k ≤ m) :
    1 - (m:ℝ)*n^2*θ^2/48 ≤ cos (offset θ m n k d) :=
  have b := offset_bounds ht hd hd' hk
  have hsq := sq_le_sq' b.1 b.2
  have ht' : 6 * (m:ℝ) ≤ (n:ℝ)^2 :=
    by nlinarith [show 100 ≤ (n:ℝ) by exact_mod_cast hn, show (m:ℝ) ≤ n by exact_mod_cast hmn]
  have h := mul_le_mul_of_nonneg_right ht' (show 0 ≤ (m:ℝ)*θ^2 by positivity)
  le_trans (by linarith only [hsq,h]) Real.one_sub_sq_div_two_le_cos

theorem combining {x y a b t : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hy : x*(1-a) ≤ y) (hb : 1-b ≤ t) :
    x*(1-a-b) ≤ y*t :=
  calc
    _ ≤ x*((1-a)*t) := mul_le_mul_of_nonneg_left
      (by linarith only [hb, mul_le_mul_of_nonneg_left ht' ha]) hx
    _ = (x*(1-a))*t := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hy ht

theorem part_zero (hmn : m ≤ n) (hk : k ≤ m) (d : ℕ) :
    proj (part m n k) d 0 = area 0 m n k := by
  rw [proj_part (le_refl 0) (by rw [mul_zero]; positivity) hmn hk d]
  simp [offset]

theorem proj_box_pos {m n d : ℕ} (hmn : m ≤ n) : 0 < proj (box m n) d 0 := by
  rw [proj_box]
  exact sum_pos (fun k hk =>
    let h := Nat.le_of_lt_succ (mem_range.mp hk)
    by rw [part_zero hmn h]
       exact area_pos (le_refl 0) (by rw [mul_zero]; positivity) hmn h)
    ⟨0, mem_range.mpr (Nat.succ_pos _)⟩

theorem part_lower (hmn : m ≤ n) (hn : 100 ≤ n) (hd : m*n ≤ 2*d) (hd' : 2*d ≤ m*n+m)
    (ht : 0 ≤ θ) (ha : ((m:ℝ)+n)*θ < 2*π) (hb : (m:ℝ)*θ < π) (hk : k ≤ m)
    (ham : area 0 m n k * (1 - 5*(m:ℝ)*n^2*θ^2/48) ≤ area θ m n k) :
    proj (part m n k) d 0 * (1 - (m:ℝ)*n^2*θ^2/8) ≤ proj (part m n k) d θ := by
  rw [part_zero hmn hk, proj_part ht ha hmn hk,
    show 1 - (m:ℝ)*n^2*θ^2/8 =
        1 - 5*(m:ℝ)*n^2*θ^2/48 - (m:ℝ)*n^2*θ^2/48 by ring]
  exact combining (area_pos (le_refl 0) (by rw [mul_zero]; positivity) hmn hk).le
    (by positivity) (offset_cos_nonneg ht hd hd' hk hb) (Real.cos_le_one _) ham
    (cos_lower hmn hn hd hd' ht hk)

end
end DK72.Phase

namespace DK72
open Finset Real Phase

theorem box_lower {m n d : ℕ} {θ : ℝ} (hmn : m ≤ n) (hn : 100 ≤ n) (hd : m*n ≤ 2*d)
    (hd' : 2*d ≤ m*n+m) (ht : 0 ≤ θ) (ha : ((m:ℝ)+n)*θ < 2*π) (hb : (m:ℝ)*θ < π) :
    proj (box m n) d 0 * (1 - (m:ℝ)*n^2*θ^2/8) ≤ proj (box m n) d θ := by
  rw [proj_box, proj_box, Finset.sum_mul]
  exact sum_le_sum fun _ hk =>
    let hk' := Nat.le_of_lt_succ (mem_range.mp hk)
    part_lower hmn hn hd hd' ht ha hb hk' (mag_lower ht ha hmn hn hk')

end DK72

