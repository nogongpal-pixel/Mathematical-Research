module

public import MirrorPeriods.Index.Orbit

/-!
# Squared growth and separation between successive scales
-/

@[expose] public section
namespace MirrorPeriods.Index

variable {e k i j : ℕ} {x : ℤ} {v : State}

theorem syl_mono : Monotone syl := by
  exact monotone_nat_of_le_succ fun i => next_ge (syl i)

theorem syl_large (i : ℕ) : (i:ℤ)+2 ≤ syl i := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [syl, next, Nat.cast_add, Nat.cast_one]
    linarith only [ih, mul_nonneg (show 0 ≤ syl i from by omega)
      (show 0 ≤ syl i - 2 by omega)]

theorem feasible_one (hx : 2 ≤ x) : Feasible x 1 := by
  have hz : 1 ≤ (x-1)^2 := one_le_pow₀ (by omega)
  have hu : 2 ≤ next x := hx.trans (next_ge x)
  have hh : 2 ≤ x*(x-1)^2 := hx.trans (le_mul_of_one_le_right (by omega) hz)
  unfold Feasible
  linarith only [hu, mul_le_mul_of_nonneg_right hh (show 0 ≤ next x-1 by omega)]

theorem stage_pos (e k i : ℕ) : 1 ≤ (stage e k i).P := (bounds _ _).P

theorem stage_square (hi : i < k) :
    (stage e k (i+1)).P^2 ≤ (stage e k i).P := by
  rw [stage_step hi]
  simpa only [one_mul] using (feasible_one (syl_ge (e+i))).square (syl_ge (e+i))
    (show Bounds (next (syl (e+i))) (stage e k (i+1)) from
      bounds (e+i+1) (k-(i+1)))

theorem stage_power (h : i+j ≤ k) :
    (stage e k (i+j)).P^(2^j) ≤ (stage e k i).P := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, pow_succ', pow_mul]
    refine (pow_le_pow_left₀ (sq_nonneg _) (stage_square ?_) _).trans (ih ?_)
    all_goals omega

theorem stage_anti (hij : i ≤ j) (hj : j ≤ k) :
    (stage e k j).P ≤ (stage e k i).P := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  exact (le_self_pow₀ (stage_pos ..) (pow_ne_zero _ (by decide : (2:ℕ) ≠ 0))).trans
    (stage_power hj)

def rho (e k : ℕ) := syl (e+k)-1

def deltaP (v : State) := v.P - v.g

structure Separated (r : ℤ) (v : State) : Prop where
  left : r*deltaP v + r^2 ≤ v.P
  right : v.P ≤ 4*r^2*deltaP v
  pos : 0 < deltaP v

theorem rho_large (e k : ℕ) : (k:ℤ)+1 ≤ rho e k := by
  unfold rho
  have := syl_large (e+k)
  omega

theorem last_step (e k : ℕ) : stage e (k+1) k = step initial (rho e k + 1) := by
  rw [stage, Nat.add_sub_cancel_left, rho, sub_add_cancel, exact_succ]
  rfl

theorem separated_last {r : ℤ} (hr : 1 ≤ r) : Separated r (step initial (r+1)) := by
  have ht : deltaP (step initial (r+1)) = r := by simp [deltaP, step, initial]
  constructor
  all_goals rw [ht]
  all_goals try simp only [step, initial, extra, one_mul, add_sub_cancel_right, mul_one]
  all_goals linarith only [hr, pow_le_pow_right₀ hr (by decide : 1 ≤ (2:ℕ)),
    pow_le_pow_right₀ hr (by decide : 2 ≤ (3:ℕ))]

theorem Separated.next_step {r : ℤ} (hs : Separated r v)
    (hr : 1 ≤ r) (hx : 2 ≤ x) (hz : x-1 ≤ r) (hv : 1 ≤ v.t) :
    Separated r (step v x) := by
  have he : 1 ≤ extra v.t x := le_add_of_nonneg_right
    (mul_nonneg (sq_nonneg _) (show 0 < v.t from hv).le)
  have hl : 2 ≤ shift x v := hx.trans (le_mul_of_one_le_right (by omega) he)
  have hp : (step v x).P = shift x v * v.P := by simp only [step, shift]; ring
  have hd : deltaP (step v x) = shift x v * deltaP v + (x-1) := by
    simp only [deltaP, step, shift]
    ring
  constructor
  all_goals rw [hd]
  all_goals try rw [hp]
  · linarith only [mul_le_mul_of_nonneg_left hs.left (show 0 ≤ shift x v by omega),
      mul_le_mul_of_nonneg_left hz (show 0 ≤ r by omega),
      mul_le_mul_of_nonneg_right hl (sq_nonneg r)]
  · linarith only [mul_le_mul_of_nonneg_left hs.right (show 0 ≤ shift x v by omega),
      mul_nonneg (sq_nonneg r) (show 0 ≤ x-1 by omega)]
  exact add_pos (mul_pos (by omega) hs.pos) (by omega)

theorem separated (e : ℕ) (hi : i ≤ k) :
    Separated (rho e k) (stage e (k+1) i) := by
  have hr : 1 ≤ rho e k := by have := rho_large e k; omega
  induction hi using Nat.decreasingInduction with
  | self => rw [last_step]; exact separated_last hr
  | of_succ i hi ih =>
    rw [stage_step (show i < k+1 by omega)]
    exact ih.next_step hr (syl_ge _) (sub_le_sub (syl_mono (Nat.add_le_add_left hi.le e)) le_rfl)
      (bounds _ _).t

theorem stage_large (e : ℕ) (hi : i ≤ k) : rho e k ≤ (stage e (k+1) i).P := by
  have hr : 1 ≤ rho e k := by have := rho_large e k; omega
  have hs := separated e hi
  exact ((le_mul_of_one_le_right (show 0 ≤ rho e k by omega) hs.pos).trans
    (le_add_of_nonneg_right (sq_nonneg (rho e k)))).trans hs.left

theorem power_large (e : ℕ) (h : i+j ≤ k) :
    (rho e k)^j ≤ (stage e (k+1) i).P := by
  have hr : 1 ≤ rho e k := by have := rho_large e k; omega
  exact (pow_le_pow_right₀ hr (Nat.lt_two_pow_self (n := j)).le).trans
    ((pow_le_pow_left₀ (show 0 ≤ rho e k by omega) (stage_large e h) _).trans
    (stage_power (Nat.le_succ_of_le h)))

end MirrorPeriods.Index
