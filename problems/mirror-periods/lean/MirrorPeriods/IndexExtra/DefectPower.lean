module

public import MirrorPeriods.IndexExtra.WordGap
public import MirrorPeriods.IndexExtra.SharpGap
public import MirrorPeriods.Index.Quadratic

/-!
# An explicit eighth-power scale for the common divisor
-/

@[expose] public section
namespace MirrorPeriods.Index

variable {e R k n : ℕ} {h c : ℤ}

/-- The binary code and both polynomial exponents admit a common comparison factor. -/
theorem word_gap_stage (e : ℕ) (hR : 4*k+4 ≤ R) :
    WordGap k (stage e (R+1) (2*k)).P (deltaP (stage e (R+1) (2*k)))
      (stage e (R+1) (2*k+k)).P (rho e R) (wordProd (bitP e (R+1)) (2*k) k) := by
  have hρ : 4 ≤ rho e R := by have := rho_large e R; omega
  have hs := separated e (show 2*k ≤ R by omega)
  have hj : 2*k+k ≤ R := by omega
  refine ⟨hρ, hs.pos, (le_add_of_nonneg_right (sq_nonneg _)).trans hs.left,
    hs.right.trans ?_, ?_, word_pos _ _ _, word_bound e (Nat.le_succ_of_le hj),
    fun hne => word_separate e (Nat.le_succ_of_le hj) hne⟩
  · exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hρ (sq_nonneg _)).trans_eq (by ring)) hs.pos.le
  apply le_trans _ (sharp_gap e hj).2.2
  apply pow_le_pow_right₀ (rho_one ..)
  have hb : k+4 ≤ R-(2*k+k) := by omega
  apply le_trans _ (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide : 0 < 2) hb))
  rw [spanA,pow_add]
  have hl : 1 ≤ (2:ℕ)^k := one_le_pow₀ (by decide)
  omega

theorem code_length (hk : 16 ≤ k) : 1024*(k+1) ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    omega

theorem small_budget (hk : 16 ≤ k) (hR : 4*k+4 ≤ R) : 4*budget k+6 < 2^R := by
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2) hR)
  rw [budget, pow_add, mul_comm 4 k, pow_mul]
  have hl : 1 ≤ ((2:ℕ)^k)^3 := one_le_pow₀ (one_le_pow₀ (by decide))
  have hm := Nat.mul_le_mul_right ((2^k)^3) (code_length hk)
  nlinarith only [hl, hm, Nat.zero_le (k*((2^k)^3))]

theorem binary_loss (he : 1 ≤ e) (he' : e ≤ 2) (hc : |c| ≤ 8)
    (hk : 16 ≤ k) (hR : 4*k+4 ≤ R) (hh : 0 ≤ h)
    (hp : h ∣ c*(exactState e (R+1)).P+1)
    (hg : h ∣ charge (syl e) (exactState e (R+1)) * (exactState e (R+1)).g - 1) :
    h^(2^k) ≤ (exactState e (R+1)).P^16 := by
  obtain ⟨a, ha, hb, hv⟩ := binary_auxiliary hc he' k
  have hz : ∑ i, |a i| < rho e R := by
    apply lt_of_lt_of_le _ (rho_lower he R)
    exact hb.trans_lt (pow_lt_pow_right₀ (by decide) (small_budget hk hR))
  have hu := (word_gap_stage e hR).integer ha hz (hv (by omega) hp hg)
  apply (pow_le_pow_left₀ hh hu (2^k)).trans
  rw [← pow_mul, spanA, show 2*(8*2^k)*2^k = 2^(2*k)*16 by rw [two_mul k, pow_add]; ring,
    pow_mul]
  apply pow_le_pow_left₀ (pow_pos (stage_pos ..) _).le
  simpa only [Nat.zero_add, stage_zero] using
    stage_power (e := e) (i := 0) (j := 2*k) (k := R+1) (by omega)

def block (n : ℕ) := (count n-5)/4

theorem parity_bounds (n : ℕ) :
    1 ≤ (row n).start ∧ (row n).start ≤ 2 ∧ |(row n).mult| ≤ 8 := by
  rcases row_cases n with h | h <;> rw [h] <;> decide

theorem block_bounds (hn : 140 ≤ n) :
    16 ≤ block n ∧ n ≤ 8*block n+18 ∧ 4*block n+5 ≤ count n := by
  have hd := dimension_eq n (by omega)
  have he := parity_bounds n
  unfold block
  omega

/-- In the paper's notation, with ℓ = 2^k, the defect satisfies h^ℓ ≤ m^8. -/
theorem defect_power (hn : 140 ≤ n) : (defect n:ℤ)^(2^(block n)) ≤ (mPrime n)^8 := by
  obtain ⟨he,he',hc⟩ := parity_bounds n
  obtain ⟨hk,_,hr⟩ := block_bounds hn
  have hu : (data n).P^16 ≤ (mPrime n)^8 := by
    rw [show 16 = 2*8 by decide, pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) (group_order n).1 _
  apply le_trans _ hu
  have hp := divides_prod n
  have hg : (defect n:ℤ) ∣ charge (startX n) (data n)*(data n).g-1 := by
    rw [charge, mul_right_comm]
    exact divides_alt n
  unfold data startX at *
  obtain ⟨R,hR⟩ := Nat.exists_eq_succ_of_ne_zero (show count n ≠ 0 by omega)
  rw [hR] at hp hg ⊢
  exact binary_loss he he' hc hk (by omega) (Int.natCast_nonneg _) hp hg

end MirrorPeriods.Index
