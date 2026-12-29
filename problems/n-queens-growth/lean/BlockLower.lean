import Toroidal
import FiveBlocks

/-!
# Integer lower bound for the bounded common family

The only external input in the argument is a weak form of the toroidal
queens counting theorem. All constants and powers in the induction are
natural numbers. The proof requires the input only for sufficiently large
orders, since `Bcap_pos` handles the complete initial interval.
-/
namespace QueensBlocks

/-- A consequence of Bowtell and Keevash, *The n-queens problem*, Theorem 1.2.
An explicit hypothesis. The theorem itself is not formalized here. -/
def ToroidalLower : Prop :=
  ∃ C N : Nat, ∀ n ≥ N, (n%6 = 1 ∨ n%6 = 5) → n^n ≤ C^n * (toroidal n).length

/-- An interval of length at least four contains an order prime to six.
We also record the inequalities used to compare the powers of k, b and n. -/
theorem block_split {k : Nat} (hk : 1232 ≤ k) :
    ∃ b n : Nat, k = b + 5*n ∧ 4 ≤ b ∧ b < k ∧ n ≤ 2*b ∧ 5*b ≤ 3*n ∧
      k ≤ 11*b ∧ k ≤ 6*n ∧ (n%6 = 1 ∨ n%6 = 5) := by
  let a := (5*k+27)/28
  let n := if a%6=0 then a+1 else if a%6=1 then a else a+(5-a%6)
  have h : a ≤ n ∧ n ≤ a+3 ∧ (n%6 = 1 ∨ n%6 = 5) := by
    dsimp [n]
    split <;> try split
    all_goals omega
  have lo : 5*k ≤ 28*n := by dsimp [a] at h; omega
  have hi : 11*n ≤ 2*k := by dsimp [a] at h; omega
  exact ⟨k-5*n,n,by omega,by omega,by omega,by omega,by omega,by omega,by omega,h.2.2⟩

variable {k b n C D : Nat}

private theorem block_power (hb : 4 ≤ b) (hlo : n ≤ 2*b) (hhi : 5*b ≤ 3*n)
    (hk : k = b + 5*n) (kb : k ≤ 11*b) (kn : k ≤ 6*n)
    (hD : 264*C ≤ D)
    (lower : n^n ≤ C^n * (toroidal n).length)
    (small : b^b ≤ D^b * Bcap b) : k^k ≤ D^k * Bcap k := by
  obtain ⟨H,prof,size⟩ := profile_exists n
  have blocks := five_blocks hb hlo hhi prof
  rw [← hk] at blocks
  have inner : k^n ≤ (24*C)^n * H.length := by
    calc
      _ ≤ (6*n)^n := Nat.pow_le_pow_left kn n
      _ = 6^n * n^n := Nat.mul_pow _ _ _
      _ ≤ 6^n * (C^n * (4^n * H.length)) :=
        Nat.mul_le_mul_left _ (Nat.le_trans lower (Nat.mul_le_mul_left _ size))
      _ = _ := by
        rw [show (24:Nat) = 6*4 by rfl,Nat.mul_pow (6*4),Nat.mul_pow 6]
        ac_rfl
  have outer : k^b ≤ 11^(n*5) * (D^b * Bcap b) := by
    calc
      _ ≤ (11*b)^b := Nat.pow_le_pow_left kb _
      _ = 11^b * b^b := Nat.mul_pow _ _ _
      _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) small
  calc
    k^k = k^b * (k^n)^5 := by rw [← Nat.pow_mul, ← Nat.pow_add, Nat.mul_comm n, ← hk]
    _ ≤ (11^(n*5) * (D^b * Bcap b)) * ((24*C)^n * H.length)^5 :=
      Nat.mul_le_mul outer (Nat.pow_le_pow_left inner _)
    _ = D^b * (264*C)^(n*5) * (Bcap b * H.length^5) := by
      rw [show 264*C = 11*(24*C) by omega, Nat.mul_pow 11, Nat.mul_pow ((24*C)^n), ← Nat.pow_mul]
      ac_rfl
    _ ≤ D^b * D^(n*5) * Bcap k :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hD _)) blocks
    _ = _ := by rw [← Nat.pow_add, Nat.mul_comm n, ← hk]

/-- Uniformly for every k ≥ 4. The constant absorbs every initial term up to
the threshold N of the external toroidal estimate. -/
theorem capped_power (h : ToroidalLower) :
    ∃ D : Nat, ∀ k ≥ 4, k^k ≤ D^k * Bcap k := by
  obtain ⟨C,N,lower⟩ := h
  let D := max 1232 (max (6*N) (264*C))
  refine ⟨D, ?_⟩
  intro k hk
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases small : k ≤ D
    · exact Nat.le_trans (Nat.pow_le_pow_left small k) (Nat.le_mul_of_pos_right _ (Bcap_pos hk))
    obtain ⟨b,n,eq,hb,lt,hlo,hhi,kb,kn,mod⟩ := block_split (k := k) (by dsimp [D] at small; omega)
    exact block_power hb hlo hhi eq kb kn (by dsimp [D]; omega)
      (lower n (by dsimp [D] at small; omega) mod) (ih b lt hb)

end QueensBlocks
