import GridWitness
import GridNumeric
import VertexTheorem
import FoldTheorem

/-! Integer forms of the joint limit, with no real analysis library.
A single interval of any specified width works simultaneously on both
residues, and divides by two exactly for the orientation-free count. -/
namespace QueensGrowth
open QueensGrid QueensGeometry

theorem grid_limits {c : Int} (hc : c=0 ∨ c=1) :
    RootTests c (fun k => total (orderNat k c)) Below Above ∧
    RootTests c (fun k => total (orderNat k c) / 2^k) (halfTest Below) (halfTest Above) :=
  QueensV.roots_of_approximation hc (QueensFold.approximation hc)

private theorem last_price {a b : Nat} (low : Below a b) :
    ∃ i ≥ a, Below i b ∧ ¬ Below (i+1) b := by
  generalize h : b-a = t
  induction t generalizing a with
  | zero =>
    have lt := separated low numeric_above
    rw [Nat.mul_comm a 1250] at lt
    omega
  | succ t ih =>
    by_cases next : Below (a+1) b
    · obtain ⟨i,hi,yes,no⟩ := ih next (by omega)
      exact ⟨i,by omega,yes,no⟩
    exact ⟨a,Nat.le_refl _,low,next⟩

theorem grid_precision (p : Nat) :
    ∃ i b, 0<i ∧ 2*p < b ∧ Below i b ∧ Above (i+2) b := by
  let b := 100+2*p
  have hb : 0<b := by unfold b; omega
  have seed : Below 1 b := by
    rcases located 1 b 13 100 (by decide) hb (by decide) (by decide)
        (by unfold b; omega) with good|bad
    · exact good
    exact False.elim (Nat.lt_irrefl _ (separated uniform_below bad))
  obtain ⟨i,hi,lo,no⟩ := last_price seed
  have up := located (i+1) b (i+2) b (by omega) hb (by omega) hb
    (Nat.mul_lt_mul_of_pos_right (by omega) hb)
  exact ⟨i,b,hi,by unfold b; omega,lo,up.resolve_left no⟩

theorem grid_interval {i b j d : Nat} (low : Below i b) (high : Above j d) :
    ∃ N, ∀ n ≥ N, n%4 ≤ 1 → ∀ a, CountsN n a →
      let k := n/4
      (i*n)^k ≤ b^k*a ∧ d^k*a ≤ (j*n)^k ∧
      (i*n)^k ≤ (2*b)^k*(a/2^k) ∧ (2*d)^k*(a/2^k) ≤ (j*n)^k := by
  obtain ⟨L₀,l₀⟩ := (grid_limits (c:=1) (Or.inr rfl)).1.1 _ _ low
  obtain ⟨L₁,l₁⟩ := (grid_limits (c:=0) (Or.inl rfl)).1.1 _ _ low
  obtain ⟨U₀,u₀⟩ := (grid_limits (c:=1) (Or.inr rfl)).1.2 _ _ high
  obtain ⟨U₁,u₁⟩ := (grid_limits (c:=0) (Or.inl rfl)).1.2 _ _ high
  refine ⟨4*(L₀+L₁+U₀+U₁),?_⟩
  intro n large good a count
  have lohi : (i*n)^(n/4) ≤ b^(n/4)*a ∧ d^(n/4)*a ≤ (j*n)^(n/4) := by
    rw [(countsN_iff n a).mp count]
    rcases (show n%4 = 0 ∨ n%4 = 1 by omega) with h|h
    · have e : orderNat (n/4) 1 = n := by unfold orderNat; omega
      simpa only [e] using And.intro (l₀ (n/4) (by omega)) (u₀ (n/4) (by omega))
    · have e : orderNat (n/4) 0 = n := by unfold orderNat; omega
      simpa only [e] using And.intro (l₁ (n/4) (by omega)) (u₁ (n/4) (by omega))
  have split : 2^(n/4)*(a/2^(n/4)) = a := by
    rw [(countsN_iff n a).mp count,total,if_pos good,exact_scaled,factor]
  have eq (x : Nat) : (2*x)^(n/4)*(a/2^(n/4)) = x^(n/4)*a := by
    rw [Nat.mul_pow,Nat.mul_comm (2^(n/4)),Nat.mul_assoc,split]
  exact ⟨lohi.1,lohi.2,by rw [eq]; exact lohi.1,by rw [eq]; exact lohi.2⟩

end QueensGrowth
