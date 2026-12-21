import QProof.TailUniform
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A discrete estimate for the Fourier tail at arbitrarily large widths

A weighted partial sum of a binomial expansion controls the residual
coefficient recurrence. The proof uses only ordered rational arithmetic.
-/

namespace QProof.Tail

open Finset

private def bin (m i : ℕ) : ℚ := (m.choose i : ℚ) * (1/8)^i
private def M (m j : ℕ) : ℚ := ∑ i ∈ range (j+1), bin m i

private theorem bin_nonneg (m i : ℕ) : 0 ≤ bin m i :=
  mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)

private theorem M_mono (m : ℕ) {i j : ℕ} (h : i ≤ j) : M m i ≤ M m j :=
  sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => bin_nonneg m _)

private theorem M_nonneg (m j : ℕ) : 0 ≤ M m j :=
  sum_nonneg (fun _ _ => bin_nonneg m _)

private theorem M_max (m j : ℕ) (h : j ≤ m) : M m j ≤ (9/8:ℚ)^m := by
  refine (M_mono m h).trans_eq ?_
  simp only [M, bin, show (9/8:ℚ) = 1/8+1 by norm_num, add_pow, one_pow, one_mul, mul_comm]

private theorem bin_step (m i : ℕ) (hi : i ≤ m) :
    (m:ℚ) * bin m i = 8*((i:ℚ)+1) * bin m (i+1) + (i:ℚ) * bin m i := by
  have h := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_succ_right_eq m i)
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hi] at h
  simp only [bin, pow_succ]
  linarith only [congrArg (· * ((1/8:ℚ)^i)) h]

private theorem M_growth (m j : ℕ) (h : j ≤ m) :
    (m:ℚ) * M m j ≤ (9*(j:ℚ)+8) * M m (j+1) := by
  have shift : (∑ i ∈ range (j+1), bin m (i+1)) ≤ M m (j+1) :=
    (le_add_of_nonneg_right (bin_nonneg m 0)).trans_eq (sum_range_succ' (bin m) _).symm
  have br : (m:ℚ) * M m j ≤
      (∑ i ∈ range (j+1), (8*((j:ℚ)+1)*bin m (i+1) + (j:ℚ)*bin m i)) := by
    rw [M, mul_sum]
    exact sum_le_sum fun i hi =>
      have hij := Nat.le_of_lt_succ (mem_range.mp hi)
      have hij' : (i:ℚ) ≤ j := Nat.cast_le.mpr hij
      have hs : 8*((i:ℚ)+1) ≤ 8*((j:ℚ)+1) := by linarith only [hij']
      (bin_step m i (hij.trans h)).trans_le <| add_le_add
        (mul_le_mul_of_nonneg_right hs (bin_nonneg m (i+1)))
        (mul_le_mul_of_nonneg_right hij' (bin_nonneg m i))
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at br
  have hst := mul_le_mul_of_nonneg_left shift (show 0 ≤ 8*((j:ℚ)+1) by positivity)
  have hst' := mul_le_mul_of_nonneg_left (M_mono m (Nat.le_succ j)) (Nat.cast_nonneg (α := ℚ) j)
  exact br.trans ((add_le_add hst hst').trans_eq (by ring))

private def fac (s : ℕ) : ℚ := (s.factorial : ℚ) * 2^s

private theorem fac_nonneg (s : ℕ) : 0 ≤ fac s :=
  mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)

private theorem fac_step (s : ℕ) : fac (s+1) = 2 * ((s:ℚ)+1) * fac s := by
  simp only [fac, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  ring

private theorem fac_collapse (s : ℕ) (x : ℚ) :
    fac (s+2)*x + ((s:ℚ)+2)^2 * (fac (s+1)*x) +
      (2*((s:ℚ)+2)*((s:ℚ)+1)*fac s) * ((3*(s:ℚ)+8)*x) =
    fac (s+3)*x := by
  simp only [show s+3 = s+2+1 by rfl, show s+2 = s+1+1 by rfl,
    fac_step, Nat.cast_add, Nat.cast_one]
  ring

private theorem M_step (m s : ℕ) (h : s ≤ m) :
    (m:ℚ) * M m (s/3) ≤ (3*(s:ℚ)+8) * M m ((s+3)/3) := by
  have hi : 3 * ((s/3:ℕ):ℚ) ≤ s := by exact_mod_cast (show 3 * (s/3) ≤ s by omega)
  rw [show (s+3)/3 = s/3+1 by omega]
  exact (M_growth m (s/3) (by omega)).trans
    (mul_le_mul_of_nonneg_right (by linarith only [hi]) (M_nonneg m _))

private theorem B_major (m s : ℕ) (h : s ≤ m) :
    (B m s : ℚ) ≤ fac s * M m (s/3) := by
  have h₀ : M m 0 = 1 := by simp [M, bin]
  induction s using Nat.strong_induction_on with
  | h s ih =>
    match s with
    | 0 => simp [fac, h₀, (B_init m).1]
    | 1 => norm_num [fac, h₀, (B_init m).2.1]
    | 2 => norm_num [fac, h₀, (B_init m).2.2, Nat.factorial_succ]
    | i+3 =>
      have hsmall (j : ℕ) (hj : j < i+3) :
          (B m j : ℚ) ≤ fac j * M m ((i+3)/3) :=
        (ih j hj (by omega)).trans
          (mul_le_mul_of_nonneg_left (M_mono m (by omega)) (fac_nonneg j))
      simp only [B_step, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      refine le_trans (add_le_add (add_le_add (hsmall (i+2) (by omega))
        (mul_le_mul_of_nonneg_left (hsmall (i+1) (by omega)) (by positivity))) ?_)
        (fac_collapse i (M m ((i+3)/3))).le
      have hf := fac_nonneg i
      have c₁ : 0 ≤ 2*(m:ℚ)*((i:ℚ)+2)*((i:ℚ)+1) := by positivity
      have c₂ : 0 ≤ 2*((i:ℚ)+2)*((i:ℚ)+1)*fac i := by positivity
      exact (mul_le_mul_of_nonneg_left (ih i (by omega) (by omega)) c₁).trans
        (Eq.trans_le (by ring) (mul_le_mul_of_nonneg_left (M_step m i (by omega)) c₂))

theorem B_large_bound (m s : ℕ) (h : s ≤ m) :
    (B m s : ℚ) ≤ (s.factorial:ℚ) * 2^s * (9/8:ℚ)^m :=
  (B_major m s h).trans
    (mul_le_mul_of_nonneg_left (M_max m (s/3) (by omega)) (fac_nonneg s))

private theorem seven_pow (m s : ℕ) (hs : 3*s ≤ m) :
    (7/10:ℚ)^(m-s) ≤ (79/100:ℚ)^m := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (3:ℕ) ≠ 0 by decide)).mp
  rw [← pow_mul, ← pow_mul, Nat.mul_comm m 3, pow_mul (79/100:ℚ)]
  calc
    _ ≤ (7/10:ℚ)^(2*m) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = ((7/10:ℚ)^2)^m := pow_mul _ _ _
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by norm_num) _

private theorem falling (m s : ℕ) (hm : 300 ≤ m) (hs : s ≤ m) :
    (7/10:ℚ)^(m-s) * (m.descFactorial s : ℚ) ≤ (79/100:ℚ)^m * (m:ℚ)^s := by
  induction s with
  | zero => simpa using seven_pow m 0 (by omega)
  | succ s ih =>
    by_cases h : 3*(s+1) ≤ m
    · exact mul_le_mul (seven_pow m _ h)
        (by exact_mod_cast Nat.descFactorial_le_pow m (s+1))
        (Nat.cast_nonneg _) (by positivity)
    · have hsm : ((m-s:ℕ):ℚ) ≤ (7/10:ℚ)*m := by
        have h' : 10*((m-s:ℕ):ℚ) ≤ 7*m := by
          exact_mod_cast (show 10*(m-s) ≤ 7*m by omega)
        linarith only [h']
      rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ (m:ℚ)]
      have H := ih (by omega)
      rw [show m-s = m-(s+1)+1 by omega, pow_succ] at H
      calc
        _ ≤ (7/10:ℚ)^(m-(s+1)) * ((7/10*m) * m.descFactorial s) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hsm (Nat.cast_nonneg _)) (by positivity)
        _ = ((7/10:ℚ)^(m-(s+1)) * (7/10) * m.descFactorial s) * m := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right H (Nat.cast_nonneg _)).trans_eq
          (mul_assoc _ _ _)

private theorem Tq_geometric (m w : ℕ) (hm : 300 ≤ m) :
    Tq m m w ≤ 7 * (m:ℚ)^3 * (7/10)^w := by
  have hl : (300:ℚ) ≤ m := by exact_mod_cast hm
  have h₂ : (300:ℚ)^2 ≤ (m:ℚ)^2 := pow_le_pow_left₀ (by norm_num) hl _
  have h₃ : (300:ℚ)^3 ≤ (m:ℚ)^3 := pow_le_pow_left₀ (by norm_num) hl _
  match w with
  | 0 => simp only [(Tq_small m m).1, pow_zero, mul_one, le_refl]
  | 1 =>
    rw [(Tq_small m m).2.1]
    linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ (m:ℚ)^2 by positivity), h₂]
  | 2 =>
    rw [(Tq_small m m).2.2.1]
    linarith only [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg m), hl]
  | 3 =>
    rw [(Tq_small m m).2.2.2]
    linarith only [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg m), hl]
  | i+4 =>
    have hl' : (l₂ m:ℚ) = 6 := by simp [l₂, show ¬m ≤ 12 by omega]
    rw [Tq_large m m (i+4) (by omega), hl']
    have hden : (1:ℚ) ≤ ((i+4-3:ℕ):ℚ) := by exact_mod_cast (show 1 ≤ i+4-3 by omega)
    rw [show (21/(5*6):ℚ) = 7/10 by norm_num, div_le_iff₀ (lt_of_lt_of_le zero_lt_one hden)]
    have hpow : (1/8:ℚ)^(i+4) ≤ (7/10:ℚ)^(i+4) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have c : (6/2:ℚ)^3 + 16384 ≤ 7*(m:ℚ)^3 := by linarith only [h₃]
    calc
      _ ≤ ((6/2:ℚ)^3 + 16384)*(7/10)^(i+4) :=
        (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hpow (by norm_num))).trans_eq (add_mul _ _ _).symm
      _ ≤ _ := (mul_le_mul_of_nonneg_right c (by positivity)).trans
        (le_mul_of_one_le_right (by positivity) hden)

private theorem term_bound (m s : ℕ) (hm : 300 ≤ m) (hs : s ≤ m) :
    term m m s ≤ 7 * (m:ℚ)^3 * (89/100)^m := by
  have hm₀ : 0 < m := by omega
  have hf := falling m s hm hs
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul] at hf
  rw [term, div_le_iff₀ (by positivity)]
  have c : (79/100:ℚ)^m * (9/8)^m ≤ (89/100)^m := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  calc
    _ ≤ 7*(m:ℚ)^3*(7/10)^(m-s) * m.choose s *
        ((s.factorial:ℚ) * 2^s * (9/8:ℚ)^m) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (Tq_geometric m _ hm) (Nat.cast_nonneg _))
        (B_large_bound m s hs) (Nat.cast_nonneg _) (by positivity)
    _ = 7*(m:ℚ)^3 * 2^s * (9/8)^m *
        ((7/10:ℚ)^(m-s) * (s.factorial * (m.choose s:ℚ))) := by ring
    _ ≤ 7*(m:ℚ)^3 * 2^s * (9/8)^m * ((79/100)^m * (m:ℚ)^s) :=
      mul_le_mul_of_nonneg_left hf (by positivity)
    _ = 7*(m:ℚ)^3 * ((79/100:ℚ)^m * (9/8)^m) * (2*(m:ℚ))^s := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c (by positivity))
      (by positivity)

theorem V_large (m : ℕ) (hm : 300 ≤ m) : V m m ≤ 8 * (m:ℚ)^4 * (89/100)^m := by
  have h : V m m ≤ ∑ _s ∈ range (m+1), 7 * (m:ℚ)^3 * (89/100)^m :=
    sum_le_sum fun s hs => term_bound m s hm (Nat.le_of_lt_succ (mem_range.mp hs))
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h
  have hlo : (300:ℚ) ≤ m := by exact_mod_cast hm
  have c : ((m:ℚ)+1) * 7 ≤ 8*m := by linarith only [hlo]
  calc
    _ ≤ _ := h
    _ = (((m:ℚ)+1)*7) * ((m:ℚ)^3 * (89/100)^m) := by ring
    _ ≤ 8*(m:ℚ) * ((m:ℚ)^3 * (89/100)^m) := mul_le_mul_of_nonneg_right c (by positivity)
    _ = _ := by ring

private def envelope (m : ℕ) : ℚ := 64 * (m:ℚ)^11 * ((89/100)^2)^m

private theorem envelope_step (m : ℕ) (hm : 300 ≤ m) :
    envelope (m+1) ≤ envelope m := by
  have h : (300:ℚ) ≤ m := by exact_mod_cast hm
  have hstep : ((m:ℚ)+1)^11 ≤ ((301/300)*(m:ℚ))^11 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [h]) _
  have hsmall : (301/300:ℚ)^11 * (89/100)^2 ≤ 1 := by norm_num
  simp only [envelope, Nat.cast_add, Nat.cast_one, pow_succ ((89/100:ℚ)^2)]
  calc
    _ ≤ 64 * ((301/300)*(m:ℚ))^11 * (((89/100)^2)^m * (89/100)^2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep (by norm_num)) (by positivity)
    _ = (64 * (m:ℚ)^11 * ((89/100)^2)^m) * ((301/300:ℚ)^11 * (89/100)^2) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hsmall

private theorem envelope_small (m : ℕ) (hm : 300 ≤ m) : envelope m < 4 := by
  induction m, hm using Nat.le_induction with
  | base =>
    have hs : ((89/100:ℚ)^2)^5 ≤ 1/3 := by norm_num
    have hc := pow_le_pow_left₀ (by positivity) hs 60
    rw [← pow_mul] at hc
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hc
      (show 0 ≤ 64 * ((300:ℕ):ℚ)^11 by positivity)) (by norm_num [div_pow])
  | succ j hj ih => exact lt_of_le_of_lt (envelope_step j hj) ih

theorem V_nonneg (m n : ℕ) : 0 ≤ V m n :=
  sum_nonneg fun s _ =>
    show 0 ≤ term m n s from
    div_nonneg (mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity))
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (by positivity)

theorem over300_tail_bound (m : ℕ) (hm : 300 ≤ m) :
    (m:ℚ)^3 * V m m ^ 2 < 4 := by
  have hv := V_nonneg m m
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv (V_large m hm) 2)
    (show 0 ≤ (m:ℚ)^3 by positivity)
  exact lt_of_le_of_lt (h.trans_eq (show _ = envelope m by
    rw [envelope, ← pow_mul, Nat.mul_comm 2 m]
    ring))
    (envelope_small m hm)

/-- The discrete tail bound for all widths in the Fourier range.
This concerns the rational majorant itself. -/
theorem full_tail_bound (m n : ℕ) (hm : 7 ≤ m) (hmn : m ≤ n) (hn : 100 ≤ n) :
    (m:ℚ)^3 * V m n ^ 2 < 4 := by
  by_cases hu : m ≤ 300
  · exact uniform_tail_bound m n hm hu hmn hn
  · exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (V_nonneg m n) (V_mono m n m hm (by omega) hmn) 2)
        (by positivity))
      (over300_tail_bound m (by omega))

end QProof.Tail
