import GridRate

/-!
# An upper Euler approximant for the factorial correction

The monotone lower approximant (1 + 1/b)^b controls all but the first
b successive ratios of h^h / h!, where h = floor(n/2). Moving from
exponent b to b+1 adds 3n factors. The discarded prefix and the possible
odd-order correction together cost at most b(6b+3) further factors.
Choosing b = 12p absorbs the entire error into 2^n.
-/
namespace QueensGrid
open QueensGrowth QueensShift QueensPerm

variable {b n p e : Nat}

private theorem shorten (hb : 0 < b) {s r K : Nat} (h : (b+1)^s ≤ K*b^s)
    (hrs : r ≤ s) : (b+1)^r ≤ K*b^r := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := s-r) hb)
  calc
    _ ≤ (b+1)^r * (b+1)^(s-r) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ b) _)
    _ = (b+1)^s := by rw [← Nat.pow_add,Nat.add_sub_of_le hrs]
    _ ≤ K*b^s := h
    _ = _ := by rw [Nat.mul_assoc K,← Nat.pow_add,Nat.add_sub_of_le hrs]

private theorem extra_cost (hb : 0 < b) (big : 12*p ≤ b) (he : e ≤ 6*n) :
    ((b+1)^e)^p ≤ 2^n * (b^e)^p := by
  have h := Nat.pow_le_pow_left (doubling (L := b) (n := 6*p) (by omega)) n
  rw [Nat.mul_pow, ← Nat.pow_mul (b+1), ← Nat.pow_mul b] at h
  rw [← Nat.pow_mul,← Nat.pow_mul]
  apply shorten hb h
  rw [Nat.mul_right_comm 6]
  exact Nat.mul_le_mul_right _ he

private theorem factorial_part (hb : 0 < b) (hn : b ≤ n/2) :
    (b+1)^(b*((n/2-b)*6)) * adjNum n ≤ b^(b*((n/2-b)*6)) * adjDen n := by
  have h := Nat.pow_le_pow_left (fact_start hb hn) 6
  rw [Nat.mul_pow,Nat.mul_pow] at h
  simp only [adjNum,adjDen,Nat.pow_mul]
  exact h

private theorem expand (a b t u e F p : Nat) (split : (b+1)*t = b*u+e) :
    ((a^(b+1))^t * F)^p = (a^e)^p * (a^(b*u) * F)^p := by
  rw [← Nat.pow_mul,split,Nat.add_comm,Nat.pow_add,Nat.mul_assoc,Nat.mul_pow]

theorem stirling (p : Nat) (hp : 0 < p) :
    ∃ b : Nat, 0 < b ∧ Eventually (fun n =>
      (((b+1)^(b+1))^(3*n) * adjNum n)^p ≤ 2^n * ((b^(b+1))^(3*n) * adjDen n)^p) := by
  let b := 12*p
  have hb : 0 < b := by unfold b; omega
  refine ⟨b,hb,b*(2*b+1),?_⟩
  intro n hn
  have hn' : b ≤ n/2 := by
    have h := Nat.mul_le_mul_left b (show 2 ≤ 2*b+1 by omega)
    omega
  let u := (n/2-b)*6
  have range : u ≤ 3*n ∧ 3*n-u ≤ 6*b+3 := by unfold u; omega
  let e := b*(3*n-u)+3*n
  have he : e ≤ 6*n := by
    have h := Nat.mul_le_mul_left b range.2
    rw [show 6*b+3 = (2*b+1)*3 by omega,← Nat.mul_assoc b] at h
    unfold e
    omega
  have split : (b+1)*(3*n) = b*u+e := by
    unfold e
    rw [← Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_of_le range.1,Nat.succ_mul]
  rw [expand _ _ _ _ _ _ _ split, expand b _ _ _ _ _ _ split, ← Nat.mul_assoc (2^n)]
  exact Nat.mul_le_mul (extra_cost hb (Nat.le_refl _) he)
    (Nat.pow_le_pow_left (factorial_part hb hn') _)

#print axioms stirling
end QueensGrid
