import QProof.TailRational
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace QProof.Tail

private theorem B_scale (n p : ℕ) (r : ℚ) (hr : 1 ≤ r)
    (eq : (n:ℚ) = r*p) (s : ℕ) :
    (B n s : ℚ) ≤ r^(s/3) * B p s := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    match s with
    | 0 => simp [(B_init n).1, (B_init p).1]
    | 1 => simp [(B_init n).2.1, (B_init p).2.1]
    | 2 => simp [(B_init n).2.2, (B_init p).2.2]
    | j+3 =>
      simp only [B_step, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, eq]
      have hr₀ : 0 ≤ r := le_trans zero_le_one hr
      have hi (i : ℕ) (h : i < j+3) : (B n i : ℚ) ≤ r^((j+3)/3) * B p i :=
        (ih i h).trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ hr (by omega)) (Nat.cast_nonneg _))
      refine (add_le_add (add_le_add (hi (j+2) (by omega))
        (mul_le_mul_of_nonneg_left (hi (j+1) (by omega)) (by positivity)))
        (mul_le_mul_of_nonneg_left (ih j (by omega)) (by positivity))).trans_eq ?_
      rw [show (j+3)/3 = j/3 + 1 by omega, pow_succ]
      ring

private def degree : ℕ → ℕ
  | 0 => 3
  | 1 => 2
  | 2 => 1
  | 3 => 1
  | _ => 0

private theorem T_scale (m n p w : ℕ) (r : ℚ) (eq : (n:ℚ) = r*p) :
    Tq m n w = r^(degree w) * Tq m p w := by
  match w with
  | 0 | 1 | 2 | 3 =>
    simp only [Tq_small, degree, eq]
    ring
  | j+4 => simp [degree, Tq, T]

private theorem degree_bound (m s : ℕ) (hm : 7 ≤ m) :
    degree (m-s) + s/3 ≤ s := by
  unfold degree
  split <;> omega

private theorem term_nonneg (m n s : ℕ) : 0 ≤ term m n s := by
  exact div_nonneg (mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity))
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (by positivity)

theorem V_mono (m n p : ℕ) (hm : 7 ≤ m) (hp : 0 < p) (hpn : p ≤ n) :
    V m n ≤ V m p := by
  let r : ℚ := n/p
  have hr : 1 ≤ r := (le_div_iff₀ (by positivity : 0 < (p : ℚ))).mpr
    (by simpa using (Nat.cast_le (α := ℚ)).mpr hpn)
  have eq : (n : ℚ) = r*p := (div_mul_cancel₀ _ (by positivity : (p:ℚ) ≠ 0)).symm
  refine Finset.sum_le_sum (fun s _ => ?_)
  have hn := hp.trans_le hpn
  have h₀ : 0 ≤ r := le_trans zero_le_one hr
  have h₁ : 0 ≤ Tq m p (m-s) := div_nonneg (Nat.cast_nonneg _) (by positivity)
  have ht := T_scale m n p (m-s) r eq
  have hb := B_scale n p r hr eq s
  have hg := pow_le_pow_right₀ hr (degree_bound m s hm)
  rw [term, term, div_le_div_iff₀ (by positivity) (by positivity), ht, eq]
  calc
    _ ≤ r ^ degree (m-s) * Tq m p (m-s) * (m.choose s : ℚ) *
        (r ^ (s/3) * B p s) * (2*(p:ℚ))^s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity)) (by positivity)
    _ = r ^ (degree (m-s)+s/3) * (Tq m p (m-s) * (m.choose s : ℚ) *
        B p s * (2*(p:ℚ))^s) := by ring
    _ ≤ r ^ s * (Tq m p (m-s) * (m.choose s : ℚ) * B p s * (2*(p:ℚ))^s) :=
      mul_le_mul_of_nonneg_right hg (by positivity)
    _ = _ := by ring

/-- Uniform tail bound for all heights in the certified range of widths. -/
theorem uniform_tail_bound (m n : ℕ) (hm : 7 ≤ m) (hu : m ≤ 300)
    (hmn : m ≤ n) (hn : 100 ≤ n) :
    (m : ℚ)^3 * V m n ^ 2 < 4 :=
  lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => term_nonneg m n i)
        (V_mono m n (max 100 m) hm (by omega) (max_le hn hmn)) 2)
      (by positivity))
    (rational_tail_bound m hm hu)


end QProof.Tail
