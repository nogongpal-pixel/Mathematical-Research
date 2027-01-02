/-
Model ID: GPT-6 (exact ID unavailable)
Clearing across residual changes of test and across face charts.
-/
import Multiplicities

namespace BKN.LocalFactors
variable {A R : Type} {s : Anchored.Ops A}

namespace LinearFactor
variable (d : LinearFactor s R)

def Clear (l : List R) (u : Nat → A) := s.Ends (d.factors l u)

def Additive := ∀ a x y z w, d.diff a (s.add x y) (s.add z w) =
    s.add (d.diff a x z) (d.diff a y w)

section Count
variable [DecidableEq R]

theorem present (a : R) (l : List R) : 0 < count a (a::l) :=
  Nat.lt_of_lt_of_le
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self 0)
      (Nat.le_of_eq (show unitCount a a = 1 from if_pos rfl).symm))
    (Nat.le_add_right _ _)

theorem absent (a : R) : ∀ k : List R, (∀ b, b ∈ k → b ≠ a) → count a k = 0
  | [], _ => rfl
  | b::k, h =>
    let e : unitCount a b = 0 := if_neg (fun u => h b (.head _) u.symm)
    (congrArg (· + count a k) e).trans
      ((Nat.zero_add _).trans (absent a k (fun x hx => h x (.tail _ hx))))

private theorem strip : ∀ n a b : Nat, n+a = n+b → a = b
  | 0, a, b, e => (Nat.zero_add a).symm.trans (e.trans (Nat.zero_add b))
  | n+1,a,b,e => strip n a b (Nat.succ.inj
      ((Nat.succ_add n a).symm.trans (e.trans (Nat.succ_add n b))))

theorem change : ∀ l k u, (∀ x, count x l = count x k) →
    d.Clear k u → d.Clear l u
  | [], [], _, _, h => h
  | [], a::l, _, e, _ => False.elim (Nat.ne_of_lt (present a l) (e a))
  | a::l, k, u, e, h =>
    match d.take a k u h with
    | .inl ne => False.elim (Nat.ne_of_lt (present a l)
        ((e a).trans (absent a k ne)).symm)
    | .inr ⟨r,z,w⟩ => change l r (d.step a u)
        (fun x => strip _ _ _ ((e x).trans (z x))) w

end Count

theorem compact : ∀ (l : List R) u, s.Ends u → d.Clear l u
  | [], _, h => h
  | a::l, u, h => compact l (d.step a u) (d.finiteStep a h)

theorem sumRule (ad : d.Additive) : ∀ l u v w, (∀ j, u j = s.add (v j) (w j)) →
    ∀ j, d.factors l u j = s.add (d.factors l v j) (d.factors l w j)
  | [], _, _, _, e, _ => e _
  | a::l, u, v, w, e, n =>
    sumRule ad l (d.step a u) (d.step a v) (d.step a w) (fun j =>
      (congrArg (fun x => d.diff a x (u j)) (e (j+1))).trans
        ((congrArg (d.diff a _) (e j)).trans (ad a _ _ _ _))) n

theorem sum (ad : d.Additive) (l : List R) {u v} (hu : d.Clear l u) (hv : d.Clear l v) :
    d.Clear l (fun j => s.add (u j) (v j)) :=
  let ⟨M,hM⟩ := hu
  let ⟨N,hN⟩ := hv
  ⟨M+N,fun n =>
    let a := (congrArg (d.factors l u)
      ((Nat.add_assoc n M N).symm.trans (Nat.add_right_comm n M N))).trans (hM (n+N))
    let b := (congrArg (d.factors l v) (Nat.add_assoc n M N).symm).trans (hN (n+M))
    (d.sumRule ad l (fun j => s.add (u j) (v j)) u v (fun _ => rfl) _).trans
      ((congrArg (fun x => s.add x (d.factors l v (n+(M+N)))) a).trans
        ((congrArg (s.add s.zero) b).trans s.addZero))⟩

theorem shift (l : List R) {u v} (a b : Nat) (e : ∀ j, u (j+a) = v (j+b))
    (hv : d.Clear l v) : d.Clear l u :=
  let ⟨N,hN⟩ := hv
  let r := fun j => v (j+b)
  ⟨N+a,fun n =>
    (congrArg (d.factors l u) (Nat.add_assoc n N a).symm).trans
      ((d.shiftFactors l r u a (fun i => (e i).symm) (n+N)).symm.trans
        ((d.shiftFactors l r v b (fun _ => rfl) (n+N)).trans
          ((congrArg (d.factors l v) (Nat.add_right_comm n N b)).trans (hN (n+b)))))⟩

variable {I : Type} {rank : I → Nat} {Clean Local : I → (Nat → A) → Prop}

theorem combine (ad : d.Additive) (l : List R) (i : I)
    (plain : ∀ u, Clean i u → d.Clear l u)
    (lower : ∀ k, rank k < rank i → ∀ u, Local k u → d.Clear l u)
    {u} (h : s.Pieces rank Clean Local i u) : d.Clear l u :=
  Anchored.Ops.Pieces.rec (rank := rank) (Local := Local) (motive := fun t _ => d.Clear l t)
    (fun g => d.compact l _ g) (fun g => plain _ g)
    (fun lt g => lower _ lt _ g)
    (fun _ _ x y => d.sum ad l x y)
    (fun a b e _ x => d.shift l a b e x) h

theorem descend (ad : d.Additive) (l : List R)
    (plain : ∀ i u, Clean i u → d.Clear l u)
    (cut : ∀ i u, Local i u → s.Pieces rank Clean Local i u) :
    ∀ i u, Local i u → d.Clear l u :=
  let go : ∀ n i, rank i = n → ∀ u, Local i u → d.Clear l u :=
    fun n => Nat.strongRecOn
      (motive := fun n => ∀ i, rank i = n → ∀ u, Local i u → d.Clear l u)
      n (fun _ ih i hi _ h => d.combine ad l i (plain i)
        (fun k lt => ih _ (Nat.lt_of_lt_of_le lt (Nat.le_of_eq hi)) k rfl) (cut i _ h))
  fun i => go _ i rfl

end LinearFactor

/-- Closure under finite sums, shifts and finite changes. All constants
are already included in the allowed matrix coefficients. -/
def Span (s : Anchored.Ops A) (P : (Nat → A) → Prop) (u : Nat → A) :=
  s.Pieces (fun _ : Unit => 0) (fun _ => P) (fun _ _ => False) () u

theorem spanClear {P : (Nat → A) → Prop} (d : LinearFactor s R) (ad : d.Additive)
    (l : List R) (h : ∀ u, P u → d.Clear l u) {u} (w : Span s P u) : d.Clear l u :=
  d.combine ad l () h (fun _ _ _ f => False.elim f) w

end BKN.LocalFactors
#print axioms BKN.LocalFactors.LinearFactor.change
#print axioms BKN.LocalFactors.LinearFactor.descend
#print axioms BKN.LocalFactors.spanClear
