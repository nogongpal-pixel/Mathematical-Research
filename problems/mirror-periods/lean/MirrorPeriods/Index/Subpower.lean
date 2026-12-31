module

public import MirrorPeriods.Index.Winner

/-!
# The common divisor is eventually smaller than every fixed positive power
-/

@[expose] public section
namespace MirrorPeriods.Index

variable {e k j q : ℕ}

def cutoff (j : ℕ) := 4*j+(3*width (2^j)+1)+3

theorem gap_stage (e : ℕ) (hk : cutoff j ≤ k) :
    Gap (2^j) (stage e (k+1) (3*j)).P (deltaP (stage e (k+1) (3*j)))
      (stage e (k+1) (4*j)).P (rho e k) := by
  unfold cutoff at hk
  have hr := rho_large e k
  have hr4 : 4 ≤ rho e k := by omega
  have hs := separated e (show 3*j ≤ k by omega)
  refine ⟨hr4, hs.pos, (le_add_of_nonneg_right (sq_nonneg _)).trans hs.left,
    hs.right.trans ?_, power_large e ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hr4 (sq_nonneg _)).trans_eq (by ring)) hs.pos.le
  · omega
  rw [show 4*j = 3*j+j by omega]
  exact stage_power (by omega)

theorem width_small (hj : 18*q ≤ 2^j) : (2*width (2^j)+2)*q ≤ 2^(3*j) := by
  let l := (2:ℕ)^j
  have hl : 1 ≤ l := Nat.one_le_pow _ _ (by decide)
  rw [mul_comm 3 j, pow_mul]
  change (2*(8*l^2)+2)*q ≤ l^3
  have h1 := Nat.mul_le_mul_right q (one_le_pow₀ hl (n:=2))
  have h2 := Nat.mul_le_mul_right (l^2) (show 18*q ≤ l from hj)
  linarith only [h1,h2]

theorem subpower_aux (e : ℕ) (c : ℤ) (q : ℕ) : ∃ K : ℕ, ∀ {k : ℕ} {h : ℤ},
    K ≤ k → 0 ≤ h → h ∣ c*(exactState e k).P+1 →
    h ∣ charge (syl e) (exactState e k) * (exactState e k).g - 1 →
    h^q ≤ (exactState e k).P := by
  let j := 18*q
  obtain ⟨a, ha, hs⟩ := orbit_aux c e j
  let norm := ∑ i, |a i|
  refine ⟨max (cutoff j) norm.toNat + 1, ?_⟩
  intro k h hk hh hp hg
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have ht : cutoff j ≤ k := by omega
  have hr : norm < rho e k := by have := rho_large e k; omega
  have hi : 4*j ≤ k+1 := by unfold cutoff at ht; omega
  have hu := (gap_stage e ht).integer ha hr (hs hi hp hg)
  refine (pow_le_pow_left₀ hh hu q).trans ?_
  rw [← pow_mul]
  refine (pow_le_pow_right₀ (stage_pos ..) (width_small (show 18*q ≤ 2^j from Nat.lt_two_pow_self.le))).trans ?_
  simpa only [Nat.zero_add, stage_zero] using
    stage_power (e := e) (i := 0) (j := 3*j) (k := k+1) (by omega)

/-- Uniformly in both parities, the loss is subpower in the product. -/
theorem subpower (q : ℕ) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (defect n:ℤ)^q ≤ (data n).P := by
  obtain ⟨K₁,h₁⟩ := subpower_aux odd.start odd.mult q
  obtain ⟨K₂,h₂⟩ := subpower_aux even.start even.mult q
  refine ⟨2*(K₁+K₂+2), ?_⟩
  intro n hn
  have hp : (defect n:ℤ) ∣ (row n).mult*(exactState (row n).start (count n)).P+1 :=
    divides_prod n
  have hg : (defect n:ℤ) ∣ charge (startX n) (data n)*(data n).g-1 := by
    rw [charge, mul_right_comm]
    exact divides_alt n
  unfold startX data at *
  rcases row_cases n with ho|he
  · rw [ho] at hp hg ⊢
    refine h₁ ?_ (Int.natCast_nonneg _) hp hg
    rw [count, ho, odd]
    simp only
    omega
  rw [he] at hp hg ⊢
  refine h₂ ?_ (Int.natCast_nonneg _) hp hg
  rw [count, he, even]
  simp only
  omega

end MirrorPeriods.Index
