import Permutations

namespace QueensGrowth
open QueensPerm

def ordinary (n : Nat) : List (List Nat) :=
  (permute (List.range n)).filter (fun xs => decide
    (xs.zipIdx.Pairwise fun p q => p.1 + p.2 ≠ q.1 + q.2 ∧ p.1 + q.2 ≠ q.1 + p.2))

def Q (n : Nat) := (ordinary n).length
def orderNat (k : Nat) (c : Int) := 4*k + (1-c).toNat

theorem mem_ordinary (n) (xs : List Nat) :
    xs ∈ ordinary n ↔ xs.Perm (List.range n) ∧
    xs.zipIdx.Pairwise (fun p q => p.1 + p.2 ≠ q.1 + q.2 ∧ p.1 + q.2 ≠ q.1 + p.2) := by
  simp only [ordinary, List.mem_filter, mem_permute, decide_eq_true_eq]

theorem nd_ordinary (n : Nat) : (ordinary n).Nodup :=
  (nd_permute List.nodup_range).sublist (List.filter_sublist)

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

/-- For eventually positive f,g this expresses log f - log g = o(k). -/
def SameRate (f g : Nat → Nat) : Prop :=
  ∀ m : Nat, 0 < m → ∃ N, ∀ k ≥ N,
    (f k)^m ≤ 2^k * (g k)^m ∧ (g k)^m ≤ 2^k * (f k)^m

def width (k : Nat) := Nat.log2 k + 2
def loss (k : Nat) := k / (width k * width k)
def steps (k : Nat) := k - loss k
def script (k : Nat) := (2*k)^(6*loss k)

theorem step_sum (k : Nat) : steps k + loss k = k :=
  Nat.sub_add_cancel (Nat.div_le_self _ _)

theorem script_small {k m : Nat} (hk : 2^(48*m) ≤ k) :
    script k ^ (8*m) ≤ 2^k := by
  have hk' : k ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hk)
  have hw : 48*m ≤ width k := Nat.le_trans ((Nat.le_log2 hk').mpr hk) (Nat.le_add_right _ _)
  have h : 2*k ≤ 2^width k := by
    have p := Nat.lt_log2_self (n := k)
    unfold width
    rw [Nat.pow_succ]
    omega
  have e : width k * (6*loss k) * (8*m) ≤ k := by
    calc
      _ = loss k * (width k * (48*m)) := by rw [show (48:Nat) = 6*8 by rfl]; ac_rfl
      _ ≤ loss k * (width k * width k) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hw)
      _ ≤ k := Nat.div_mul_le_self _ _
  calc
    _ ≤ ((2^width k)^(6*loss k))^(8*m) :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_left h _) _
    _ ≤ _ := by rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.mul_assoc] <;>
                  exact Nat.pow_le_pow_right (by decide) e

end QueensGrowth
