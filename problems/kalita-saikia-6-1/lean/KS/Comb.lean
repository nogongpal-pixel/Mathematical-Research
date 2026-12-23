import KS.Basic

/-! Finite binomial cutoffs used for the two congruences. -/

namespace KS

lemma expand32 (k : ℕ) (X : Series) :
    (32:Series) ∣ (1+2*X)^k -
      (1 + 2*(k:Series)*X + 4*(k.choose 2:Series)*X^2 +
        8*(k.choose 3:Series)*X^3 + 16*(k.choose 4:Series)*X^4) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨R,hR⟩ := ih
    refine ⟨R * (1+2*X) + (k.choose 4:Series)*X^5, ?_⟩
    rw [pow_succ, sub_eq_iff_eq_add.mp hR]
    simp only [Nat.choose_succ_succ,Nat.choose_one_right,Nat.cast_add,Nat.cast_succ]
    ring

lemma expand128 (k : ℕ) (X : Series) :
    (128:Series) ∣ (1+8*X)^k -
      (1 + 8*(k:Series)*X + 64*(k.choose 2:Series)*X^2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨R,hR⟩ := ih
    refine ⟨R * (1+8*X) + 4*(k.choose 2:Series)*X^3, ?_⟩
    rw [pow_succ, sub_eq_iff_eq_add.mp hR]
    simp only [Nat.choose_succ_succ,Nat.choose_one_right,Nat.cast_add,Nat.cast_succ]
    ring

lemma choose_even {k : ℕ} (h : k%4=1) : 2 ∣ k.choose 2 ∧ 2 ∣ k.choose 3 := by
  obtain ⟨r,rfl⟩ : ∃ r, k = 4*r+1 := ⟨k/4,by omega⟩
  clear h
  induction r with
  | zero => decide
  | succ r ih =>
    rw [show 4*(r+1)+1 = 4*r+1+1+1+1+1 by omega]
    generalize 4*r+1 = n at *
    simp only [Nat.choose_succ_succ,Nat.choose_one_right,Nat.choose_zero_right,Nat.reduceSucc]
    omega

end KS
