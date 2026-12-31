module

public import MirrorPeriods.IndexExtra.Budgets
public import MirrorPeriods.Index.Sylvester

/-!
# Sharp separation estimates at every backward stage
-/

@[expose] public section
namespace MirrorPeriods.Index

variable {r x : ℤ} {v : State} {e R i : ℕ}

/-- The spare cubic term pays for the additive shift at the next step. -/
def Spare (r : ℤ) (v : State) := r^2 * deltaP v + r^3 ≤ 2*v.P

theorem last_cubic (hr : 1 ≤ r) : r^3 ≤ (step initial (r+1)).P := by
  simp only [step, initial, extra, one_mul, add_sub_cancel_right, mul_one]
  nlinarith

theorem spare_last (hr : 1 ≤ r) : Spare r (step initial (r+1)) := by
  have hd : deltaP (step initial (r+1)) = r := by simp [deltaP, step, initial]
  rw [Spare, hd]
  linarith only [last_cubic hr]

theorem Spare.propagate (hs : Spare r v) (hr : 1 ≤ r) (hx : 2 ≤ x)
    (hz : x-1 ≤ r) (hv : 1 ≤ v.t) : Spare r (step v x) := by
  have he : 1 ≤ extra v.t x := le_add_of_nonneg_right
    (mul_nonneg (sq_nonneg _) (show 0 < v.t from hv).le)
  have hl : 2 ≤ shift x v := hx.trans (le_mul_of_one_le_right (by omega) he)
  have hp : (step v x).P = shift x v * v.P := by simp only [step, shift]; ring
  have hd : deltaP (step v x) = shift x v * deltaP v + (x-1) := by
    simp only [deltaP, step, shift]; ring
  unfold Spare at *
  rw [hp,hd]
  linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ shift x v by omega),
    mul_le_mul_of_nonneg_left hz (sq_nonneg r),
    mul_le_mul_of_nonneg_right hl (pow_pos (show 0 < r by omega) 3).le]

theorem rho_one (e R : ℕ) : 1 ≤ rho e R := base_one (e+R)

theorem spare (e : ℕ) (hi : i ≤ R) : Spare (rho e R) (stage e (R+1) i) := by
  induction hi using Nat.decreasingInduction with
  | self => rw [last_step]; exact spare_last (rho_one ..)
  | of_succ i hi ih =>
    rw [stage_step (show i < R+1 by omega)]
    exact ih.propagate (rho_one ..) (syl_ge _)
      (sub_le_sub (syl_mono (Nat.add_le_add_left hi.le e)) le_rfl) (bounds _ _).t

/-- Both sides of the gap lemma, with denominators cleared. -/
theorem sharp_gap (e : ℕ) (hi : i ≤ R) :
    (stage e (R+1) i).P ≤ 4*(rho e R)^2 * deltaP (stage e (R+1) i) ∧
    (rho e R)^2 * deltaP (stage e (R+1) i) ≤ 2*(stage e (R+1) i).P ∧
    (rho e R)^(3*2^(R-i)) ≤ (stage e (R+1) i).P := by
  refine ⟨(separated e hi).right, ?_, ?_⟩
  · exact le_trans (le_add_of_nonneg_right (pow_pos (rho_one e R) 3).le) (spare e hi)
  rw [pow_mul]
  have hr : (rho e R)^3 ≤ (stage e (R+1) R).P := by
    rw [last_step]
    exact last_cubic (rho_one ..)
  have h := stage_power (e := e) (k := R+1) (i := i) (j := R-i) (by omega)
  rw [Nat.add_sub_of_le hi] at h
  exact (pow_le_pow_left₀ (pow_pos (rho_one e R) 3).le hr _).trans h

theorem rho_lower (he : 1 ≤ e) (R : ℕ) : 2^(2^R) ≤ rho e R := by
  change 2^(2^R) ≤ base (e+R)
  induction R with
  | zero =>
    rw [pow_zero, pow_one]
    exact (show 2 ≤ base 1 by decide).trans (sub_le_sub (syl_mono he) le_rfl)
  | succ R ih =>
    rw [← add_assoc, pow_succ, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) ih 2).trans (base_sq _)

theorem rho_upper (he : e ≤ 2) (R : ℕ) : rho e R ≤ 2^(3*2^R) := by
  have hu : syl e ≤ 2^3 := (syl_mono he).trans (by decide)
  exact (sub_le_self _ (by decide : (0:ℤ) ≤ 1)).trans (syl_doubly hu R)

theorem syl_bound (n : ℕ) : base n ≤ 2^(2^n) := by
  have h := syl_doubly (e := 0) (B := 1) (by decide) n
  rw [zero_add, one_mul] at h
  exact (sub_le_self _ (by decide : (0:ℤ) ≤ 1)).trans h

end MirrorPeriods.Index
