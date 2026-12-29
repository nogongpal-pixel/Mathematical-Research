import RootPowers
import Sharp
import Residues

/-!
# Normalized root limits via positive rational tests

For a specified λ > 0, take L(a,b) to mean 0 < a/b < λ and U(a,b) to
mean a/b > λ, with positive denominators. The argument uses only rounding
inwards, so it also works for test families that omit some rationals.

`OrdinaryRoots` is the input from the ordinary queens asymptotic, with
λ = exp(−α). No logarithms, rounding errors or assumed power comparisons
between exponents 4k and 4k+1 enter the proof.
-/
namespace QueensGrowth
open QueensGeometry

abbrev Test := Nat → Nat → Prop

structure RoundedTests (L U : Test) : Prop where
  lower_pos : ∀ a b, L a b → 0 < a ∧ 0 < b
  upper_pos : ∀ a b, U a b → 0 < a ∧ 0 < b
  lower_round : ∀ a b, L a b → ∃ u v, L u v ∧ a*v < u*b
  upper_round : ∀ u v, U u v → ∃ a b, U a b ∧ a*v < u*b

/-- Integer tests for Q(n)^(1/n) / n. -/
def OrdinaryRoots (L U : Test) : Prop :=
  (∀ a b, L a b → Eventually (fun n => (a*n)^n ≤ b^n * Q n)) ∧
  (∀ a b, U a b → Eventually (fun n => b^n * Q n ≤ (a*n)^n))

/-- Integer tests for X(k)^(1/k) / n, at n = 4k+1−c. -/
def RootTests (c : Int) (X : Nat → Nat) (L U : Test) : Prop :=
  (∀ a b, L a b → Eventually (fun k => (a*orderNat k c)^k ≤ b^k * X k)) ∧
  (∀ a b, U a b → Eventually (fun k => b^k * X k ≤ (a*orderNat k c)^k))

def halfTest (T : Test) : Test := fun a b => T (2*a) b

variable {L U : Test} {c : Int} {a b k n : Nat}

theorem lower_adjust (size : n = 4*k ∨ n = 4*k+1)
    (pos : 0 < b) (large : b ≤ a*n) (test : (a*n)^n ≤ b^n * Q n) :
    ((a*n)^k)^4 ≤ (b^k)^4 * Q n := by
  rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm k]
  rcases size with eq|eq
  · exact eq ▸ test
  · apply Nat.le_of_mul_le_mul_right _ pos
    calc
      _ ≤ (a*n)^(4*k) * (a*n) := Nat.mul_le_mul_left _ large
      _ = (a*n)^n := by rw [eq, Nat.pow_succ]
      _ ≤ b^n * Q n := test
      _ = _ := by rw [eq,Nat.pow_succ]; ac_rfl

private theorem upper_adjust (size : n = 4*k ∨ n = 4*k+1)
    (pos : 0 < b) (pos' : 0 < a*n) (test : b^n * Q n ≤ (a*n)^n) :
    (b^k)^4 * Q n ≤ ((a*n)^k)^4 * (a*n) := by
  rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm k, ← Nat.pow_succ]
  calc
    _ ≤ b^n * Q n := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right pos (by omega))
    _ ≤ (a*n)^n := test
    _ ≤ _ := Nat.pow_le_pow_right pos' (by omega)

/-- From fourth-power agreement on the subexponential scale to the
normalized kth-root tests on either admissible residue class. -/
theorem root_transfer (hc : c = 0 ∨ c = 1) (round : RoundedTests L U)
    (simkin : OrdinaryRoots L U) {X : Nat → Nat}
    (rate : SameRate (fun k => X k ^ 4) (fun k => Q (orderNat k c))) :
    RootTests c X L U := by
  constructor
  · intro a b hab
    obtain ⟨u,v,huv,gap⟩ := round.lower_round a b hab
    obtain ⟨hu,hv⟩ := round.lower_pos u v huv
    have hm := Nat.mul_pos (round.lower_pos a b hab).1 hv
    obtain ⟨N,test⟩ := simkin.1 u v huv
    obtain ⟨M,approx⟩ := rate (a*v) hm
    refine ⟨N+M+v,?_⟩
    intro k hk
    have size : orderNat k c = 4*k ∨ orderNat k c = 4*k+1 := by unfold orderNat; omega
    have large : v ≤ u * orderNat k c := Nat.le_trans (by omega) (Nat.le_mul_of_pos_left _ hu)
    exact Root.from_lower hm (Nat.pow_pos (by decide)) (Nat.pow_pos hv)
      (Root.amplify hm gap k (orderNat k c))
      (lower_adjust size hv large (test _ (by omega))) (approx k (by omega)).2
  · intro u v huv
    obtain ⟨a,b,hab,gap⟩ := round.upper_round u v huv
    obtain ⟨ha,hb⟩ := round.upper_pos a b hab
    have hm := Nat.mul_pos ha (round.upper_pos u v huv).2
    obtain ⟨N,test⟩ := simkin.2 a b hab
    obtain ⟨M,approx⟩ := rate (a*v) hm
    refine ⟨N+M+(10*a*(a*v)+4)*(a*v)+1,?_⟩
    intro k hk
    have size : orderNat k c = 4*k ∨ orderNat k c = 4*k+1 := by unfold orderNat; omega
    have pos : 0 < a * orderNat k c := Nat.mul_pos ha (by omega)
    exact Root.from_upper hm (Nat.pow_pos hb)
      (Root.amplify hm gap k (orderNat k c))
      (upper_adjust size hb pos (test _ (by omega)))
      (Root.poly_exp a hm (by omega) (by omega)) (approx k (by omega)).1

/-- Dividing A by 2^k divides the normalized root by exactly two. -/
theorem scaled_root (root : RootTests c (fun k => A k c) L U) :
    RootTests c (fun k => A k c / 2^k) (halfTest L) (halfTest U) := by
  constructor
  · intro a b hab
    obtain ⟨N,test⟩ := root.1 (2*a) b hab
    refine ⟨N,fun k hk => ?_⟩
    have h := test k hk
    dsimp only at h ⊢
    rw [factor,Nat.mul_assoc 2,Nat.mul_pow 2,Nat.mul_left_comm (b^k)] at h
    rw [exact_scaled]
    exact Nat.le_of_mul_le_mul_left h (Nat.pow_pos (by decide))
  · intro a b hab
    obtain ⟨N,test⟩ := root.2 (2*a) b hab
    refine ⟨N,fun k hk => ?_⟩
    have h := test k hk
    dsimp only at h ⊢
    rw [factor,Nat.mul_assoc 2,Nat.mul_pow 2,Nat.mul_left_comm (b^k)] at h
    rw [exact_scaled]
    exact Nat.le_of_mul_le_mul_left h (Nat.pow_pos (by decide))

/-- Both claims for the actual board count at order 4k+1−c. -/
theorem normalized_roots (hc : c = 0 ∨ c = 1) (round : RoundedTests L U)
    (simkin : OrdinaryRoots L U)
    (rate : SameRate (fun k => A k c ^ 4) (fun k => Q (orderNat k c))) :
    RootTests c (fun k => total (orderNat k c)) L U ∧
    RootTests c (fun k => total (orderNat k c) / 2^k) (halfTest L) (halfTest U) := by
  have root : RootTests c (fun k => A k c) L U := root_transfer hc round simkin rate
  have eq : ∀ k, total (orderNat k c) = A k c := by
    intro k
    apply total_admissible hc
    unfold orderNat order
    omega
  simp only [eq]
  exact ⟨root, scaled_root root⟩

/-- Composition with the two explicit entropy hypotheses. -/
theorem roots_of_estimates (hc : c = 0 ∨ c = 1) (round : RoundedTests L U)
    (simkin : OrdinaryRoots L U) {reference : Nat → List QueensPadding.AugEdge → Nat}
    (lo : LowerInput c) (hi : UpperInput c reference) :
    RootTests c (fun k => total (orderNat k c)) L U ∧
    RootTests c (fun k => total (orderNat k c) / 2^k) (halfTest L) (halfTest U) :=
  normalized_roots hc round simkin (sharp_of_estimates hc lo hi).1

#print axioms roots_of_estimates
end QueensGrowth
