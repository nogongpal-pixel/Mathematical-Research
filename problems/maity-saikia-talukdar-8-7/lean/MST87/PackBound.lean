import MST87.PackBase
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Tactic.Linarith

namespace MST87
noncomputable section
open PowerSeries Finset

namespace PackBound

def Good (f : PS) (b : ℕ) : Prop :=
  ∀ n ≤ 1117, 0 ≤ coeff n f ∧ coeff n f ≤ (2:ℤ)^(n+b)

lemma step (k d n : ℕ) :
    coeff n (PF (k+1) d) = coeff n (PF k d) +
      3 * if d*(k+1) ≤ n then coeff (n-d*(k+1)) (PF k d) else 0 := by
  rw [PF, prod_range_succ, ← PF, mul_add, mul_one, mul_left_comm,
      map_add, show (3:PS) = 1+1+1 by norm_num, add_mul, add_mul, one_mul, map_add,
      map_add, coeff_mul_X_pow']
  ring

lemma rough (k d n : ℕ) :
    0 ≤ coeff n (PF k d) ∧ coeff n (PF k d) ≤ (4:ℤ)^k := by
  induction k generalizing n with
  | zero => simp [PF, coeff_one]; split <;> omega
  | succ k ih =>
    rw [step,pow_succ]
    have h1 := ih n
    have h2 := ih (n-d*(k+1))
    split <;> omega

/-- A majorant increasing to 128·2ⁿ as the number of Euler factors increases. -/
def Tight (k d : ℕ) : Prop :=
  ∀ n, coeff n (PF k d) * (2:ℤ)^k + 384*2^n ≤ 128*(2:ℤ)^(k+n)

lemma base (d : ℕ) : Tight 3 d := by
  intro n
  have h := (rough 3 d n).2
  have u : 1 ≤ (2:ℤ)^n := one_le_pow₀ (by decide)
  rw [pow_add]
  norm_num at h ⊢
  omega

lemma bound {k d : ℕ} (h : Tight k d) (n : ℕ) : coeff n (PF k d) ≤ 128*(2:ℤ)^n := by
  have h1 := h n
  have hz : 0 ≤ (2:ℤ)^n := by positivity
  apply le_of_mul_le_mul_right _ (show (0:ℤ) < 2^k by positivity)
  rw [pow_add] at h1
  linarith

lemma advance {k d : ℕ} (hd : 0 < d) (h : Tight k d) : Tight (k+1) d := by
  intro n
  have h1 := h n
  rw [step, show k+1+n=k+n+1 by omega, pow_succ 2 (k+n)]
  have hx : (if d*(k+1) ≤ n then coeff (n-d*(k+1)) (PF k d) else 0) * 2^(k+1) ≤
      128*(2:ℤ)^n := by
    split_ifs with e
    · calc
        _ ≤ (128*(2:ℤ)^(n-d*(k+1)))*2^(k+1) :=
          mul_le_mul_of_nonneg_right (bound h _) (by positivity)
        _ = 128*(2:ℤ)^(n-d*(k+1)+(k+1)) := by rw [mul_assoc, ← pow_add]
        _ ≤ _ := by
          have hh := Nat.le_mul_of_pos_left (k+1) hd
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by decide) (by omega)) (by decide)
    · simp only [zero_mul]
      positivity
  rw [pow_succ 2 k] at hx ⊢
  linarith

theorem single (k d : ℕ) (hk : 3 ≤ k) (hd : 0 < d) : Good (PF k d) 7 := by
  have h : Tight k d := by
    induction k, hk using Nat.le_induction with
    | base => exact base d
    | succ _ _ ih => exact advance hd ih
  intro n _
  refine ⟨(rough _ _ _).1, ?_⟩
  rw [add_comm n, pow_add]
  exact bound h n

/-- A convolution through degree 1117 contains fewer than 2¹¹ summands. -/
lemma prod (f g : PS) (a b : ℕ) (hf : Good f a) (hg : Good g b) :
    Good (f*g) (a+b+11) := by
  intro n hn
  rw [coeff_mul]
  constructor
  · refine sum_nonneg fun p hp => ?_
    have e := mem_antidiagonal.mp hp
    exact mul_nonneg (hf _ (by omega)).1 (hg _ (by omega)).1
  · calc
      _ ≤ ∑ _p ∈ antidiagonal n, (2:ℤ)^(n+(a+b)) := by
        refine sum_le_sum fun p hp => ?_
        have e := mem_antidiagonal.mp hp
        obtain ⟨h0,h1⟩ := hf p.1 (by omega)
        obtain ⟨h2,h3⟩ := hg p.2 (by omega)
        rw [show n+(a+b)=p.1+a+(p.2+b) by omega, pow_add 2 (p.1+a)]
        exact mul_le_mul h1 h3 h2 (by positivity)
      _ ≤ _ := by
        simp only [sum_const, Nat.card_antidiagonal, nsmul_eq_mul]
        rw [← Nat.add_assoc n (a+b) 11, pow_add 2 (n+(a+b)), mul_comm]
        exact mul_le_mul_of_nonneg_left (by norm_num; omega) (by positivity)
lemma power (f : PS) (a r : ℕ) (hf : Good f a) : Good (f^r) (r*(a+11)) := by
  induction r with
  | zero =>
    intro n _
    rw [pow_zero,coeff_one]
    split
    · exact ⟨by decide,one_le_pow₀ (by decide)⟩
    · exact ⟨le_rfl,by positivity⟩
  | succ r ih =>
    rw [pow_succ, Nat.succ_mul, ← Nat.add_assoc]
    exact prod _ _ _ _ ih hf

end PackBound

theorem PF_bound (n : ℕ) (hn : n ≤ 1117) :
    0 ≤ coeff n (PF 1117 1 ^ 14 * PF 372 3 ^ 3) ∧
      coeff n (PF 1117 1 ^ 14 * PF 372 3 ^ 3) < (2:ℤ)^1536 := by
  have u := PackBound.power _ _ 14 (PackBound.single 1117 1 (by decide) (by decide))
  have v := PackBound.power _ _ 3 (PackBound.single 372 3 (by decide) (by decide))
  have h := PackBound.prod _ _ _ _ u v n hn
  exact ⟨h.1, h.2.trans_lt (pow_lt_pow_right₀ (by decide) (by omega))⟩

end
end MST87
