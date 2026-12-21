import QProof.CenterSymm
import PhaseBase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace DK72.Phase
open Polynomial Finset Real
noncomputable section

def ph (θ : ℝ) (k : ℕ) := Complex.exp (((k:ℝ)*θ/2 : ℝ) * Complex.I)

def z (θ : ℝ) := Complex.exp ((θ:ℂ)*Complex.I)

def val (θ : ℝ) (P : ℕ[X]) := P.eval₂ (Nat.castRingHom ℂ) (z θ)

def Ray (θ : ℝ) (k : ℕ) (P : ℕ[X]) : Prop :=
  ∃ x : ℝ, 0 < x ∧ val θ P = ph θ k * (x:ℂ)

theorem ph_add (θ : ℝ) (a b : ℕ) : ph θ (a+b) = ph θ a * ph θ b := by
  simp only [ph, ← Complex.exp_add, Nat.cast_add, Complex.ofReal_div, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast]
  congr 1
  ring

theorem ph_ne (θ : ℝ) (k : ℕ) : ph θ k ≠ 0 := Complex.exp_ne_zero _

theorem double (θ : ℝ) (k : ℕ) : z θ ^ k = ph θ (2*k) := by
  rw [z, ph, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem exp_diff (x : ℝ) :
    Complex.exp ((x:ℂ)*Complex.I) - Complex.exp (-(x:ℂ)*Complex.I) =
       2 * (Real.sin x : ℂ) * Complex.I := by
  rw [Complex.ofReal_sin, Complex.two_sin, mul_assoc _ Complex.I, Complex.I_mul_I]
  ring

theorem chord (θ : ℝ) (k : ℕ) :
    z θ ^ k - 1 = ph θ k * (2*(Real.sin ((k:ℝ)*θ/2) : ℂ) * Complex.I) := by
  rw [← exp_diff, mul_sub, show Complex.exp (((k:ℝ)*θ/2 : ℝ)*Complex.I) = ph θ k by rfl,
    ← ph_add, ← two_mul, ← double, ph, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]


theorem line_scaled (θ : ℝ) (k : ℕ) :
    val θ (line k) * (z θ - 1) = z θ ^ (k+1) - 1 := by
  simp only [val, line, eval₂_finset_sum, eval₂_X_pow, geom_sum_mul]

theorem line_zero (k : ℕ) :
    val 0 (line k) = ph 0 k * (amp 0 k : ℂ) := by
  simp [val, line, eval₂_finset_sum, z, ph, amp]

theorem line_pos {θ : ℝ} {k : ℕ} (ht : 0 < θ) (ha : ((k:ℝ)+1)*θ < 2*π) :
    val θ (line k) = ph θ k * (amp θ k : ℂ) :=
  have hθ : 0 < sin (θ/2) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by nlinarith [show 0 ≤ (k:ℝ)*θ by positivity])
  have hne : (sin (θ/2):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ.ne'
  have E : z θ - 1 = ph θ 1 * (2*(Real.sin (θ/2):ℂ)*Complex.I) := by
    simpa only [pow_one, Nat.cast_one, one_mul] using chord θ 1
  have hz : z θ - 1 ≠ 0 := by
    rw [E]; exact mul_ne_zero (ph_ne _ _) (mul_ne_zero (mul_ne_zero (by norm_num) hne) Complex.I_ne_zero)
  mul_right_cancel₀ hz (by
    rw [line_scaled, chord, ph_add, E, amp, if_neg ht.ne', Nat.cast_add, Nat.cast_one, Complex.ofReal_div]
    field_simp)


theorem line_eval {θ : ℝ} {k : ℕ} (ht : 0 ≤ θ) (ha : ((k:ℝ)+1)*θ < 2*π) :
    val θ (line k) = ph θ k * (amp θ k : ℂ) :=
  ht.eq_or_lt.elim (fun he => he ▸ line_zero k) (fun hp => line_pos hp ha)



theorem mag_pos {θ : ℝ} {m n : ℕ} (ht : 0 ≤ θ) (ha : ((m:ℝ)+n)*θ < 2*π) :
    0 < mag θ m n :=
  Finset.prod_pos fun i hi =>
    have hil : (i:ℝ)+1 ≤ m := by exact_mod_cast mem_range.mp hi
    div_pos
      (amp_pos ht (lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        (by push_cast; linarith : ((↑(n+i : ℕ):ℝ)+1) ≤ (m:ℝ)+n) ht) ha))
      (amp_pos ht (lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        (hil.trans (le_add_of_nonneg_right (by positivity))) ht) ha))


theorem ratio_fac (m n : ℕ) :
    rect (m+1) n * line m = rect m n * line (n+m) :=
  mul_right_cancel₀ (mul_ne_zero (fac_ne m) (fac_ne n))
    (calc
       _ = rect (m+1) n * (fac (m+1) * fac n) := by rw [fac]; ring
       _ = fac (m+1+n) := rec_fac _ _
       _ = fac (m+n) * line (n+m) := by
         rw [show m+1+n=m+n+1 by omega, fac.eq_2, Nat.add_comm n m]
       _ = _ := by rw [← rec_fac m n]; ring)

theorem val_mul (θ : ℝ) (P Q : ℕ[X]) : val θ (P*Q) = val θ P * val θ Q :=
  eval₂_mul _ _

theorem rect_eval {θ : ℝ} {m n : ℕ} (ht : 0 ≤ θ) (ha : ((m:ℝ)+n)*θ < 2*π) :
    val θ (rect m n) = ph θ (m*n) * (mag θ m n : ℂ) := by
  induction m with
  | zero => simp [rect, val, ph, mag]
  | succ m ih =>
    have hf : ((m:ℝ)+n)*θ < 2*π := by push_cast at ha; linarith
    have hg : ((m:ℝ)+1)*θ < 2*π := by
      push_cast at ha; nlinarith [show 0 ≤ (n:ℝ)*θ by positivity]
    have hh : ((↑(n+m : ℕ):ℝ)+1)*θ < 2*π := by push_cast at *; linarith
    have hn : (amp θ m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (amp_pos ht hg).ne'
    have he := congrArg (val θ) (ratio_fac m n)
    rw [val_mul, val_mul, ih hf, line_eval ht hg, line_eval ht hh] at he
    apply mul_right_cancel₀ (mul_ne_zero (ph_ne θ m) hn)
    rw [he, mag, mag, Finset.prod_range_succ, Complex.ofReal_mul, Complex.ofReal_div, Nat.succ_mul,
      ph_add θ (m*n) n, ph_add θ n m]
    field_simp


def part (m n k : ℕ) := dist k n * rect (m-k) n

def area (θ : ℝ) (m n k : ℕ) := mag θ (m-k) n * mag θ k (n-k)

def offset (θ : ℝ) (m n k d : ℕ) : ℝ := ((m:ℝ)*n+k-2*d)*θ/2

def proj (P : ℕ[X]) (d : ℕ) (θ : ℝ) : ℝ :=
  (Complex.exp (-(d : ℂ)*θ*Complex.I) * val θ P).re

variable {m n k d : ℕ} {θ : ℝ}

theorem part_bounds (ht : 0 ≤ θ) (ha : ((m:ℝ)+n)*θ < 2*π)
    (hk : k ≤ m) (hkn : k ≤ n) :
    ((↑(m-k : ℕ):ℝ)+n)*θ < 2*π ∧ ((k:ℝ)+↑(n-k : ℕ))*θ < 2*π :=
  have hm : (0:ℝ) ≤ m := by positivity
  have hk' : (0:ℝ) ≤ k := by positivity
  by rw [Nat.cast_sub hk, Nat.cast_sub hkn]
     exact ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) ht) ha,
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) ht) ha⟩

theorem area_pos (ht : 0 ≤ θ) (ha : ((m:ℝ)+n)*θ < 2*π)
    (hmn : m ≤ n) (hk : k ≤ m) : 0 < area θ m n k :=
  have b := part_bounds ht ha hk (hk.trans hmn)
  mul_pos (mag_pos ht b.1) (mag_pos ht b.2)

theorem part_eval (ht : 0 ≤ θ) (ha : ((m:ℝ)+n)*θ < 2*π)
    (hmn : m ≤ n) (hk : k ≤ m) :
    val θ (part m n k) = ph θ (m*n+k) * (area θ m n k : ℂ) :=
  have hkn := hk.trans hmn
  have b := part_bounds ht ha hk hkn
  have e : 2*tri k+k*(n-k)+(m-k)*n = m*n+k := by
    have _h₁ := Nat.mul_le_mul_left k hkn
    have _h₂ := Nat.mul_le_mul_right n hk
    rw [tri_twice, Nat.mul_sub, Nat.sub_mul, Nat.mul_succ]; omega
  have u : dist k n = X^(tri k) * rect k (n-k) := by
    simpa only [Nat.add_sub_of_le hkn] using staircase k (n-k)
  have hm : val θ (X^(tri k)) = ph θ (2*tri k) := by rw [val, eval₂_X_pow, double]
  by rw [part, u, val_mul, val_mul, hm, rect_eval ht b.1, rect_eval ht b.2, ← e, ph_add, ph_add,
      area, Complex.ofReal_mul]
     ring

theorem proj_part (ht : 0 ≤ θ) (ha : ((m:ℝ)+n)*θ < 2*π)
    (hmn : m ≤ n) (hk : k ≤ m) (d : ℕ) :
    proj (part m n k) d θ = area θ m n k * cos (offset θ m n k d) :=
  have e : -(d : ℂ)*θ*Complex.I + (((↑(m*n+k : ℕ) : ℝ)*θ/2 : ℝ):ℂ)*Complex.I =
      (offset θ m n k d : ℂ)*Complex.I := by unfold offset; push_cast; ring
  by rw [proj, part_eval ht ha hmn hk, ph, ← mul_assoc, ← Complex.exp_add, e, mul_comm _ (area θ m n k : ℂ),
    Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem proj_box (m n d : ℕ) (θ : ℝ) :
    proj (box m n) d θ = ∑ k ∈ range (m+1), proj (part m n k) d θ := by
  simp only [box, proj, part, val, eval₂_finset_sum, Finset.mul_sum, Complex.re_sum]

theorem offset_bounds (ht : 0 ≤ θ) (hd : m*n ≤ 2*d) (hd' : 2*d ≤ m*n+m) (hk : k ≤ m) :
    -((m:ℝ)*θ/2) ≤ offset θ m n k d ∧ offset θ m n k d ≤ (m:ℝ)*θ/2 :=
  have a : (m:ℝ)*n ≤ 2*d := by exact_mod_cast hd
  have b : (2:ℝ)*d ≤ m*n + m := by exact_mod_cast hd'
  have c : (k:ℝ) ≤ m := by exact_mod_cast hk
  have f : (0:ℝ) ≤ k := by positivity
  have hu : ((m:ℝ)*n+k-2*d)*θ ≤ (m:ℝ)*θ := mul_le_mul_of_nonneg_right (by linarith) ht
  have hl : -(m:ℝ)*θ ≤ ((m:ℝ)*n+k-2*d)*θ := mul_le_mul_of_nonneg_right (by linarith) ht
  by unfold offset; constructor <;> linarith

theorem offset_cos_nonneg (ht : 0 ≤ θ) (hd : m*n ≤ 2*d) (hd' : 2*d ≤ m*n+m)
    (hk : k ≤ m) (hb : (m:ℝ)*θ < π) : 0 ≤ cos (offset θ m n k d) :=
  have b := offset_bounds ht hd hd' hk
  Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [b.1]) (by linarith [b.2])

theorem part_nonneg (hmn : m ≤ n) (hd : m*n ≤ 2*d) (hd' : 2*d ≤ m*n+m)
    (ht : 0 ≤ θ) (ha : ((m:ℝ)+n)*θ < 2*π) (hb : (m:ℝ)*θ < π) (hk : k ≤ m) :
    0 ≤ proj (part m n k) d θ := by
  rw [proj_part ht ha hmn hk]
  exact mul_nonneg (area_pos ht ha hmn hk).le (offset_cos_nonneg ht hd hd' hk hb)

end
end DK72.Phase

namespace DK72
open Polynomial Finset Real Phase

theorem box_nonneg {m n d : ℕ} {θ : ℝ} (hmn : m ≤ n) (hd : m*n ≤ 2*d) (hd' : 2*d ≤ m*n+m)
    (ht : 0 ≤ θ) (ha : ((m:ℝ)+n)*θ < 2*π) (hb : (m:ℝ)*θ < π) :
    0 ≤ (Complex.exp (-(d : ℂ)*θ*Complex.I) *
      (box m n).eval₂ (Nat.castRingHom ℂ) (Complex.exp (θ*Complex.I))).re :=
  show 0 ≤ proj (box m n) d θ from
    (proj_box m n d θ).symm ▸
      (show 0 ≤ ∑ k ∈ range (m+1), proj (part m n k) d θ from
        sum_nonneg fun _ h => part_nonneg hmn hd hd' ht ha hb (Nat.le_of_lt_succ (mem_range.mp h)))

end DK72


