import PPBernoulli
import Mathlib.Data.Nat.Choose.Central

namespace Four.Tower
open Finset

/-- Central binomial coefficients using an exact division at each step. -/
def evalBin : ℕ → ℕ
  | 0 => 1
  | n+1 => 2*(2*n+1)*evalBin n/(n+1)

theorem evalBin_correct (n : ℕ) : evalBin n = n.centralBinom := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [evalBin, ih, ← Nat.succ_mul_centralBinom_succ, Nat.mul_div_cancel_left _ (by omega)]

def eval7 (k : ℕ) : ℚ :=
  (20*(k:ℚ)^2+8*k+1) * (evalBin k : ℚ)^5 / (-4096:ℚ)^k

def eval8 (k : ℕ) : ℚ :=
  (820*(k:ℚ)^2+180*k+13) * (evalBin k : ℚ)^5 / (-(2:ℚ)^20)^k

def eval9 (k : ℕ) : ℚ :=
  (120*(k:ℚ)^2+34*k+3) * (evalBin k : ℚ)^4 * evalBin (2*k) / (2:ℚ)^(16*k)

def partialSum (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 => partialSum f n + f n

theorem prefix_eq (f : ℕ → ℚ) (n : ℕ) : partialSum f n = total f n := by
  induction n with
  | zero => simp [total, partialSum]
  | succ n ih => rw [partialSum, ih]; simp [total, sum_range_succ]

def correction (p : ℕ) : R p :=
  7 * (6:R p)⁻¹ * (p:R p)^3 * rationalResidue p (bernoulli (p-3))

private def normEval (p r : ℕ) (f : ℕ → ℚ) :=
  partialSum f (p^r) / (p:ℚ)^(2*r)

private def isResidue (p : ℕ) (q : ℚ) (x : R p) : Bool :=
  decide (¬p ∣ q.den) && decide ((q.num : R p) = x * q.den)

def checkTruncation (p r : ℕ) (z : R p) : Bool :=
  isResidue p (normEval p r eval7) (1-z) &&
  isResidue p (normEval p r eval8) (13-z) &&
  isResidue p (normEval p r eval9) (3+3*z)

private theorem isResidue_sound {p : ℕ} {q : ℚ} {x : R p}
    (h : isResidue p q x = true) : Reduced p q x := by
  simp only [isResidue, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨q.num,q.den,h.1,Rat.mul_den_eq_num _,h.2⟩

theorem checkTruncation_sound {p r : ℕ} {z : R p}
    (h : checkTruncation p r z = true) : Conclusion p r z := by
  have e7 : eval7 = t7 := by funext k; simp [eval7, t7, bin, evalBin_correct, Nat.centralBinom]
  have e8 : eval8 = t8 := by funext k; simp [eval8, t8, bin, evalBin_correct, Nat.centralBinom]
  have e9 : eval9 = t9 := by funext k; simp [eval9, t9, bin, evalBin_correct, Nat.centralBinom]
  simp only [checkTruncation, Bool.and_eq_true, normEval, prefix_eq, e7, e8, e9] at h
  exact ⟨isResidue_sound h.1.1, isResidue_sound h.1.2, isResidue_sound h.2⟩

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Certify a candidate value of the Bernoulli correction by clearing only units. -/
theorem correction_eq {p : ℕ} (hp : p.Prime) (h5 : 5 < p) (B : ℚ)
    (hb : bernoulli (p-3) = B) (z : R p)
    (hz : z * (6 * (B.den : R p)) = 7 * (p:R p)^3 * B.num) :
    correction p = z := by
  have hden : ¬ p ∣ B.den := by
    rw [← hb]
    exact bernoulli_den_unit hp (by omega)
  have unit_of : ∀ (d : ℕ), ¬p ∣ d → IsUnit (d : R p) := fun d hd =>
    (ZMod.isUnit_iff_coprime d _).mpr (((hp.coprime_iff_not_dvd.mpr hd).symm).pow_right 4)
  have h6 : ¬p ∣ 6 := by
    intro h
    have hle := Nat.le_of_dvd (by decide : 0 < 6) h
    have he : p=6 := by omega
    rw [he] at hp
    exact (by decide : ¬Nat.Prime 6) hp
  have hu : IsUnit (6:R p) := by exact_mod_cast unit_of 6 h6
  have hv := unit_of B.den hden
  apply (hu.mul hv).mul_right_cancel
  rw [hz, correction, hb, rationalResidue]
  calc
    _ = 7 * (p:R p)^3 * B.num * ((6:R p) * 6⁻¹) * ((B.den : R p) * (B.den : R p)⁻¹) := by ring
    _ = _ := by rw [ZMod.mul_inv_of_unit _ hu, ZMod.mul_inv_of_unit _ hv, mul_one, mul_one]

private theorem bernoulli4 : bernoulli 4 = -1/30 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]

theorem initial_seven : Conclusion 7 1 (correction 7) := by
  rw [correction_eq (by decide) (by decide) _ bernoulli4 0 (by decide +kernel)]
  exact checkTruncation_sound (by decide +kernel)

theorem second_seven : Conclusion 7 2 (correction 7) := by
  rw [correction_eq (by decide) (by decide) _ bernoulli4 0 (by decide +kernel)]
  exact checkTruncation_sound (by decide +kernel)

end Four.Tower
