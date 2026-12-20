import Jha.Defs
import Mathlib.Tactic.LinearCombination

/-! The rational WZ identity on the open right half-plane. -/
namespace Jha

-- Clearing denominators does not require cancellation of x, which may vanish.
private lemma shift_step {u v x b c y a d k m j f g h : ℂ}
    (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hu : v*x*b = u*y*a) :
    (v * (k*x*m*f*g*h / (d*c))) * j*c = (u * (k*m*j*y*f*g / (d*b))) * h*a := by
  field_simp
  linear_combination k*m*f*g*h*j*hu

private lemma d_ne (n : ℕ) : D n ≠ 0 :=
  pow_ne_zero 5 (ne_of_apply_ne Complex.re (by simp; positivity))

private lemma b_ne (n : ℕ) {w : ℂ} (hw : 0 < w.re) : (w+n+1)^5 ≠ 0 :=
  pow_ne_zero 5 (ne_of_apply_ne Complex.re (by simp; positivity))

/-- A shift in the second argument, valid even at zeros of the numerator. -/
private lemma shift (n : ℕ) (w : ℂ) (hw : 0 < w.re) :
    U n (w+1) * (w-2*n) * (w+n+1)^5 = U n w * (w+3*n+1) * w^5 := by
  induction n with
  | zero =>
    simp only [U, Nat.cast_zero, mul_zero, sub_zero, add_zero]
    field_simp [Complex.ne_zero_of_re_pos hw,
      show w+1 ≠ 0 from Complex.ne_zero_of_re_pos (add_pos hw zero_lt_one)]
  | succ n ih =>
    simp only [U, R, Nat.cast_succ]
    rw [show w+1-2*n-1 = w-2*n by ring,
        show w+1-2*n-2 = w-2*n-1 by ring,
        show w+1+3*n+1 = w+3*n+2 by ring,
        show w+1+3*n+2 = w+3*n+3 by ring,
        show w+1+3*n+3 = w+3*((n:ℂ)+1)+1 by ring,
        show w+1+n+1 = w+((n:ℂ)+1)+1 by ring,
        show w-2*((n:ℂ)+1) = w-2*n-2 by ring]
    exact shift_step (b_ne n hw) (by simpa only [Nat.cast_succ] using b_ne (n+1) hw) (d_ne n) ih

-- The WZ identity after clearing denominators and factoring out U.
set_option maxHeartbeats 3000000 in
private lemma polynomial (t w : ℂ) :
    (w+3*t+1)*w^5 * P (t+1) w - (w+t+1)^5 * (w-2*t-1) * P (t+1) (w-1) =
    -(2*w+t+1) * (-(t+1)^5 * (w-2*t-1)*(w-2*t-2)*(w+3*t+1)*(w+3*t+2)*(w+3*t+3)) +
      (4*t+2)^5 * (2*w+t) * (w+t+1)^5 := by
  unfold P Q
  ring

private lemma combine {u v x b y a d k p q r : ℂ} (hb : b ≠ 0) (hd : d ≠ 0)
    (hu : v*x*b = u*y*a) (hp : y*a*p - b*(x-1)*q = -(k+1)*r + d*k*b) :
    -x*p/d*v - -(x-1)*q/d*u = (k+1)*(u*(r/(d*b))) - k*u := by
  field_simp
  linear_combination -p*hu - u*hp

/-- Rational telescoping identity for the Jha pair. -/
theorem wz (n : ℕ) (w : ℂ) (hw : 0 < w.re) :
    G n (w+1) - G n w = F (n+1) w - F n w := by
  simp only [G, F, U, R, Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
    add_sub_right_comm w 1 (2*n : ℂ), ← add_assoc (2*w) (n:ℂ) 1]
  exact combine (b_ne n hw) (d_ne n) (shift n w hw) (polynomial n w)

end Jha
