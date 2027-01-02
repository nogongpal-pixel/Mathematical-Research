/-
Model ID: GPT-6 (exact ID unavailable)
Two finite arguments for the descent with a fixed spectral test.
The geometric decomposition and the unmultiplied pairings are inputs.
No library imports.
-/
namespace BKN.Anchored

/-- Index both the weights and the negatives of the simple coroots.
The first height is x. The second, possibly signed, is y - z. -/
private theorem bound {I : Type} (z : I → Nat) :
    ∀ l : List I, ∃ N, 0 < N ∧ ∀ i, i ∈ l → z i < N
  | [] => ⟨1, Nat.lt_succ_self 0, fun _ h => nomatch h⟩
  | a::l =>
    let ⟨M,hM,hm⟩ := bound z l
    ⟨M + z a, Nat.lt_of_lt_of_le hM (Nat.le_add_right _ _), fun i h =>
      match h with
      | .head _ => Nat.lt_add_of_pos_left hM
      | .tail _ g => Nat.lt_of_lt_of_le (hm i g) (Nat.le_add_right _ _)⟩

/-- One positive integer works simultaneously on all indices. Equality
of the combined height to zero imposes BOTH original equalities. -/
theorem expose {I : Type} (l : List I) (x y z : I → Nat)
    (onFace : ∀ i, i ∈ l → x i = 0 → z i ≤ y i) :
    ∃ N, 0 < N ∧ ∀ i, i ∈ l →
      z i ≤ N * x i + y i ∧ (N * x i + y i = z i ↔ x i = 0 ∧ y i = z i) :=
  let ⟨N,hN,hn⟩ := bound z l
  ⟨N,hN,fun i hi =>
    match Nat.eq_zero_or_pos (x i) with
    | .inl e =>
      let h : N * x i + y i = y i :=
        (congrArg (fun a => N * a + y i) e).trans
          ((congrArg (· + y i) (Nat.mul_zero N)).trans (Nat.zero_add _))
      ⟨Nat.le_trans (onFace i hi e) (Nat.le_of_eq h.symm),
       fun g => ⟨e,h.symm.trans g⟩, fun g => h.trans g.2⟩
    | .inr g =>
      let q := Nat.le_trans (Nat.le_of_eq (Nat.mul_one N).symm) (Nat.mul_le_mul_left N g)
      let h := Nat.lt_of_lt_of_le (hn i hi) (Nat.le_trans q (Nat.le_add_right _ (y i)))
      ⟨Nat.le_of_lt h, fun e => False.elim (Nat.ne_of_lt h e.symm),
        fun e => False.elim (Nat.ne_of_lt g e.1.symm)⟩⟩

/-- A polynomial in forward shifts. For D of degree r, list its coefficients
in descending order. On a shell sequence u, the result at n is then the
coefficient of degree n+r in D(t) times the generating series. -/
structure Ops (A : Type) where
  zero : A
  add : A → A → A
  mul : A → A → A
  addZero : add zero zero = zero
  mulZero : ∀ x, mul x zero = zero
  dist : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  swap : ∀ a b c d, add (add a b) (add c d) = add (add a c) (add b d)

namespace Ops
variable {A : Type} (s : Ops A)

def act : List A → (Nat → A) → Nat → A
  | [], _, _ => s.zero
  | a::p, u, n => s.add (s.mul a (u n)) (act p u (n+1))

def Ends (u : Nat → A) : Prop := ∃ N, ∀ n, u (n+N) = s.zero

def Clears (D : List A) (u : Nat → A) : Prop := s.Ends (s.act D u)

private theorem pair {a b c d : A} (h : a = b) (g : c = d) :
    s.add a c = s.add b d :=
  (congrArg (fun x => s.add x c) h).trans (congrArg (s.add b) g)

private theorem finite (u : Nat → A) (N : Nat) (hu : ∀ n, u (n+N) = s.zero) :
    ∀ D n, s.act D u (n+N) = s.zero
  | [], _ => rfl
  | a::p, n =>
    let l := (congrArg (s.mul a) (hu n)).trans (s.mulZero a)
    let r := (congrArg (s.act p u) (Nat.add_right_comm n N 1)).trans (finite u N hu p (n+1))
    (s.pair l r).trans s.addZero

private theorem shifted (u v : Nat → A) (a b : Nat) (hu : ∀ n, u (n+a) = v (n+b)) :
    ∀ D n, s.act D u (n+a) = s.act D v (n+b)
  | [], _ => rfl
  | c::p, n =>
    s.pair (congrArg (s.mul c) (hu n))
      ((congrArg (s.act p u) (Nat.add_right_comm n a 1)).trans
        ((shifted u v a b hu p (n+1)).trans
          (congrArg (s.act p v) (Nat.add_right_comm n b 1).symm)))

private theorem summed (u v : Nat → A) : ∀ D n,
    s.act D (fun j => s.add (u j) (v j)) n = s.add (s.act D u n) (s.act D v n)
  | [], _ => s.addZero.symm
  | a::p, n => (s.pair (s.dist a _ _) (summed u v p (n+1))).trans (s.swap _ _ _ _)

/-- The states share a single ambient test. Clean means a shell sequence
from a test function without an extra multiplier. Local includes the
extra multiplier. All constants can be absorbed into test functions. -/
inductive Pieces {I : Type} (rank : I → Nat) (Clean Local : I → (Nat → A) → Prop)
    (i : I) : (Nat → A) → Prop where
  | compact {u} : s.Ends u → Pieces rank Clean Local i u
  | residual {u} : Clean i u → Pieces rank Clean Local i u
  | face {k u} : rank k < rank i → Local k u → Pieces rank Clean Local i u
  | sum {u v} : Pieces rank Clean Local i u → Pieces rank Clean Local i v →
      Pieces rank Clean Local i (fun n => s.add (u n) (v n))
  | shift {u v} (a b : Nat) : (∀ n, u (n+a) = v (n+b)) →
      Pieces rank Clean Local i v → Pieces rank Clean Local i u

variable {I : Type} {rank : I → Nat} {Clean Local : I → (Nat → A) → Prop}

private theorem combine (D : List A) (i : I)
    (plain : ∀ u, Clean i u → s.Clears D u)
    (lower : ∀ k, rank k < rank i → ∀ u, Local k u → s.Clears D u)
    {u} (h : s.Pieces rank Clean Local i u) : s.Clears D u := by
  induction h with
  | compact h =>
    let ⟨N,g⟩ := h
    exact ⟨N,s.finite _ N g D⟩
  | residual h => exact plain _ h
  | face lt h => exact lower _ lt _ h
  | @sum u v _ _ left right =>
    let ⟨M,hM⟩ := left
    let ⟨N,hN⟩ := right
    exact ⟨M+N,fun n =>
      let l := (congrArg (s.act D u)
        ((Nat.add_assoc n M N).symm.trans (Nat.add_right_comm n M N))).trans (hM (n+N))
      let r := (congrArg (s.act D v) (Nat.add_assoc n M N).symm).trans (hN (n+M))
      (s.summed u v D _).trans ((s.pair l r).trans s.addZero)⟩
  | @shift u v a b eq _ ih =>
    let ⟨N,g⟩ := ih
    exact ⟨N+a,fun n =>
      (congrArg (s.act D u) (Nat.add_assoc n N a).symm).trans
        ((s.shifted u v a b eq D (n+N)).trans
          ((congrArg (s.act D v) (Nat.add_right_comm n N b)).trans (g (n+b))))⟩

/-- No hypothesis allows changing D on a lower face. No uniform bound
on the number of summands or their shifts is needed. -/
theorem descend (D : List A)
    (plain : ∀ i u, Clean i u → s.Clears D u)
    (cut : ∀ i u, Local i u → s.Pieces rank Clean Local i u) :
    ∀ i u, Local i u → s.Clears D u := by
  have go (r : Nat) : ∀ i, rank i = r → ∀ u, Local i u → s.Clears D u := by
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro i hir u hu
      exact s.combine D i (plain i)
        (fun k lt => ih (rank k) (hir ▸ lt) k rfl) (cut i u hu)
  exact fun i => go (rank i) i rfl

end Ops
end BKN.Anchored
#print axioms BKN.Anchored.expose
#print axioms BKN.Anchored.Ops.descend
