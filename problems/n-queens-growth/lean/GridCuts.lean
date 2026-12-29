import GridCeiling
import CloseCuts

/-! # Lower and upper rational tests for the supremum of grid entropies

A price u/v covers every admissible fractional board if it bounds
the exponential of the combined entropy per row, divided by n*exp(3).
The definition uses all upper approximations (1+1/b)^(b+1) to exp(1).
It contains neither the symmetric count nor the ordinary count.
-/
namespace QueensGrid
open QueensGrowth QueensUpper

def Covers (u v : Nat) : Prop :=
  ∀ n, 0 < n → ∀ D, 0 < D → ∀ X, Admissible n D X →
    ∀ t, n-1 ≤ t → t ≤ n → ∀ b : Nat, 0 < b →
    massPower n t D * ((b^(b+1))^(3*n) * v^n)^D ≤
      gridMoment t D X * (((b+1)^(b+1))^(3*n) * (u*n)^n)^D

def Below (a b : Nat) : Prop :=
  0 < a ∧ 0 < b ∧ ∃ x y, 0 < x ∧ 0 < y ∧ a*y < x*b ∧ ¬Covers x y

def Above (u v : Nat) : Prop :=
  0 < u ∧ 0 < v ∧ ∃ x y, 0 < x ∧ 0 < y ∧ x*v < u*y ∧ Covers x y

theorem between {a b u v : Nat} (ha : 0 < a) (hb : 0 < b) (hv : 0 < v)
    (gap : a*v < u*b) : ∃ x y, 0 < x ∧ 0 < y ∧ a*y < x*b ∧ x*v < u*y := by
  refine ⟨a*v+u*b,2*b*v,Nat.lt_of_lt_of_le (Nat.mul_pos ha hv) (Nat.le_add_right _ _),
    Nat.mul_pos (by omega) hv,?_,?_⟩
  · rw [Nat.add_mul,show a*(2*b*v)=a*v*b+a*v*b by rw [← Nat.two_mul]; ac_rfl]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right gap hb) _
  · rw [Nat.add_mul,show u*(2*b*v)=u*b*v+u*b*v by rw [← Nat.two_mul]; ac_rfl]
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right gap hv) _

theorem rounded : RoundedTests Below Above := by
  refine ⟨fun _ _ h => ⟨h.1,h.2.1⟩,fun _ _ h => ⟨h.1,h.2.1⟩,?_,?_⟩
  · rintro a b ⟨ha,hb,x,y,hx,hy,gap,bad⟩
    obtain ⟨u,v,hu,hv,g₁,g₂⟩ := between ha hb hy gap
    exact ⟨u,v,⟨hu,hv,x,y,hx,hy,g₂,bad⟩,g₁⟩
  · rintro u v ⟨hu,hv,x,y,hx,hy,gap,bd⟩
    obtain ⟨a,b,ha,hb,g₁,g₂⟩ := between hx hy hv gap
    exact ⟨a,b,⟨ha,hb,x,y,hx,hy,g₁,bd⟩,g₂⟩

theorem located : Located Below Above := by
  intro a b u v ha hb hu hv gap
  obtain ⟨x,y,hx,hy,g₁,g₂⟩ := between ha hb hv gap
  by_cases h : Covers x y
  · exact Or.inr ⟨hu,hv,x,y,hx,hy,g₂,h⟩
  · exact Or.inl ⟨ha,hb,x,y,hx,hy,g₁,h⟩

theorem covers_mono {a b u v : Nat} (h : Covers a b) (hb : 0 < b) (le : a*v ≤ u*b) :
    Covers u v := by
  intro n hn D hD X ok t lo hi r hr
  have B := h n hn D hD X ok t lo hi r hr
  apply Nat.le_of_mul_le_mul_right (c := (b^n)^D) _ (Nat.pow_pos (Nat.pow_pos hb))
  have e : a*n*v ≤ u*n*b := by
    rw [Nat.mul_right_comm a, Nat.mul_right_comm u]
    exact Nat.mul_le_mul_right _ le
  rw [Nat.mul_assoc,← Nat.mul_pow,Nat.mul_right_comm _ (v^n), Nat.mul_pow, ← Nat.mul_assoc]
  refine Nat.le_trans (Nat.mul_le_mul_right _ B) ?_
  rw [Nat.mul_assoc,Nat.mul_assoc (gridMoment _ _ _),← Nat.mul_pow,
    ← Nat.mul_pow _ (b^n) D, Nat.mul_assoc,Nat.mul_assoc _ ((u*n)^n),
    ← Nat.mul_pow (a*n),← Nat.mul_pow (u*n)]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e _)) _)

theorem ceiling : Ceiling Above := by
  rintro n hn D hD X ok t lo hi u v ⟨_,_,x,y,_,hy,gap,bd⟩ b hb
  exact covers_mono bd hy (Nat.le_of_lt gap) n hn D hD X ok t lo hi b hb

theorem separated {a b u v : Nat} (l : Below a b) (r : Above u v) : a*v < u*b := by
  obtain ⟨_,hb,x,y,_,hy,g,bad⟩ := l
  have cu : Covers u v := fun n hn D hd X ok t lo hi => ceiling n hn D hd X ok t lo hi u v r
  apply Nat.lt_of_not_ge
  intro ge
  apply bad
  apply covers_mono cu r.2.1
  apply Nat.le_of_mul_le_mul_right _ hb
  calc
    _ = u*b*y := Nat.mul_right_comm _ _ _
    _ ≤ a*v*y := Nat.mul_le_mul_right _ ge
    _ = a*y*v := Nat.mul_right_comm _ _ _
    _ ≤ x*b*v := Nat.mul_le_mul_right _ (Nat.le_of_lt g)
    _ = _ := Nat.mul_right_comm _ _ _

end QueensGrid
