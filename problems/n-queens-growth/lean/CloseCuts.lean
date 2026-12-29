import GreedyPower
import Shift

/-!
# Arbitrarily close positive tests on the ordinary queens limit

No closure axiom for the two test families is needed. Their ordinary
count inequalities imply separation and bound all lower tests by one.
Locatedness then supplies a lower and an upper test two numerator units
apart on a sufficiently fine common denominator.
-/
namespace QueensGrowth

def Located (L U : Test) : Prop :=
  ∀ a b u v : Nat, 0 < a → 0 < b → 0 < u → 0 < v → a*v < u*b → L a b ∨ U u v

variable {L U : Test} {a b u v : Nat}

theorem lower_le_one (ord : OrdinaryRoots L U) (h : L a b) : a ≤ b := by
  obtain ⟨N,test⟩ := ord.1 a b h
  let n := N+1
  have hn : 0 < n := Nat.succ_pos _
  have bound : (a*n)^n ≤ (b*n)^n := by
    rw [Nat.mul_pow b]
    exact Nat.le_trans (test n (Nat.le_succ _)) (Nat.mul_le_mul_left _ (ordinary_upper n))
  exact Nat.le_of_mul_le_mul_right (le_pow_cancel hn bound) hn

theorem lower_le_upper (ord : OrdinaryRoots L U) (lo : L a b) (hi : U u v) :
    a*v ≤ u*b := by
  obtain ⟨N,low⟩ := ord.1 a b lo
  obtain ⟨M,high⟩ := ord.2 u v hi
  let n := N+M+1
  have hn : 0 < n := Nat.succ_pos _
  have bound : (a*v*n)^n ≤ (u*b*n)^n := by
    calc
      _ = v^n * (a*n)^n := by rw [← Nat.mul_pow]; congr 1; ac_rfl
      _ ≤ v^n * (b^n * Q n) := Nat.mul_le_mul_left _ (low n (by unfold n; omega))
      _ = b^n * (v^n * Q n) := Nat.mul_left_comm _ _ _
      _ ≤ b^n * (u*n)^n := Nat.mul_le_mul_left _ (high n (by unfold n; omega))
      _ = _ := by rw [← Nat.mul_pow]; congr 1; ac_rfl
  exact Nat.le_of_mul_le_mul_right (le_pow_cancel hn bound) hn

private theorem last_lower (ord : OrdinaryRoots L U) (lo : L a b) :
    ∃ i ≥ a, L i b ∧ ¬ L (i+1) b := by
  generalize h : b-a = t
  induction t generalizing a with
  | zero =>
    refine ⟨a,Nat.le_refl _,lo,fun ha => ?_⟩
    have := lower_le_one ord ha
    omega
  | succ t ih =>
    by_cases h' : L (a+1) b
    · obtain ⟨i,hi,good,stop⟩ := ih h' (by omega)
      exact ⟨i,by omega,good,stop⟩
    exact ⟨a,Nat.le_refl _,lo,h'⟩

private theorem two_step {i p : Nat} (hp : 0 < p) (hi : 4*p ≤ i) :
    (i+2)^p ≤ 2*i^p := by
  have cmp : (i+2)*(2*p) ≤ (2*p+1)*i := by
    rw [Nat.add_mul,Nat.add_mul, Nat.one_mul,Nat.mul_comm i]
    omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := p) (show 0 < 2*p by omega))
  calc
    _ = ((i+2)*(2*p))^p := (Nat.mul_pow _ _ _).symm
    _ ≤ ((2*p+1)*i)^p := Nat.pow_le_pow_left cmp _
    _ = (2*p+1)^p * i^p := Nat.mul_pow _ _ _
    _ ≤ 2*(2*p)^p * i^p :=
      Nat.mul_le_mul_right _ (QueensShift.doubling (Nat.le_refl _))
    _ = _ := Nat.mul_right_comm _ _ _

theorem close_tests (r : RoundedTests L U) (nonempty : ∃ a b, L a b)
    (loc : Located L U) (ord : OrdinaryRoots L U) (p : Nat) (hp : 0 < p) :
    ∃ a b u v, L a b ∧ U u v ∧ (u*b)^p ≤ 2*(a*v)^p := by
  obtain ⟨a,b,lo⟩ := nonempty
  obtain ⟨ha,hb⟩ := r.lower_pos a b lo
  let D := 16*p*b
  have hD : 0 < D := Nat.mul_pos (by omega) hb
  have seed : L (4*p) D := by
    rcases loc (4*p) D (8*p) D (by omega) hD (by omega) hD
      (Nat.mul_lt_mul_of_pos_right (by omega) hD) with h|h
    · exact h
    have h₁ := lower_le_upper ord lo h
    have h₂ : D ≤ a*D := Nat.le_mul_of_pos_left _ ha
    have h₃ : 8*p*b < D := Nat.mul_lt_mul_of_pos_right (by omega) hb
    omega
  obtain ⟨i,hi,good,stop⟩ := last_lower ord seed
  have up : U (i+2) D :=
    (loc (i+1) D (i+2) D (by omega) hD (by omega) hD
      (Nat.mul_lt_mul_of_pos_right (by omega) hD)).resolve_left stop
  refine ⟨i,D,i+2,D,good,up,?_⟩
  rw [Nat.mul_pow (i+2),Nat.mul_pow i, ← Nat.mul_assoc 2]
  exact Nat.mul_le_mul_right _ (two_step hp hi)

#print axioms close_tests
end QueensGrowth
