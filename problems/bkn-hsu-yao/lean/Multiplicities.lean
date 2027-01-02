/-
Model ID: GPT-6 (exact ID unavailable)
Minimal annihilators for products of linear local factors.
Repeated factors are counted without quotienting by permutations.
-/
import LocalFactors

namespace BKN.LocalFactors
variable {A R : Type} {s : Anchored.Ops A}

namespace LinearFactor
variable (d : LinearFactor s R)

/-- Killing the whole list works. Removing ANY one factor fails.
At a cons, the recursive assertion treats omissions in the tail. -/
def Tight : List R → (Nat → A) → Prop
  | [], u => s.Ends u
  | a::l, u => (s.Ends (d.factors l u) → False) ∧ Tight l (d.step a u)

theorem allFactors : ∀ l u, d.Tight l u → s.Ends (d.factors l u)
  | [], _, h => h
  | a::l, u, h => allFactors l (d.step a u) h.2

theorem congrFactors : ∀ l u v, (∀ n, u n = v n) →
    ∀ n, d.factors l u n = d.factors l v n
  | [], _, _, h, n => h n
  | a::l, u, v, h, n =>
    congrFactors l (d.step a u) (d.step a v)
      (fun k => (congrArg (fun z => d.diff a z (u k)) (h (k+1))).trans
        (congrArg (d.diff a _) (h k))) n

theorem regularList (a : R) :
    ∀ l u, d.Regular u a → d.Regular (d.factors l u) a
  | [], _, h => h
  | b::l, u, h => regularList a l (d.step b u) (d.regularStep b a h)

theorem missing {a : R} {l k : List R} {u : Nat → A} (t : d.Tight (a::l) u)
    (h : s.Ends (d.factors k u)) (ne : ∀ b, b ∈ k → b ≠ a) : False :=
  let ⟨w,hw,he⟩ := d.regularList a l u ⟨k,ne,h⟩
  let top := d.allFactors l (d.step a u) t.2
  let endA := transport top (fun n => (d.move a l u (d.step a u) (fun _ => rfl) n).symm)
  t.1 (d.cancel a w _ hw endA he)

end LinearFactor

section Count
variable [DecidableEq R]
def unitCount (x y : R) : Nat := if x = y then 1 else 0

def count (x : R) : List R → Nat
  | [] => 0
  | a::l => unitCount x a + count x l

namespace LinearFactor
variable (d : LinearFactor s R)

/-- Move one matching factor to the front of the alternative list,
retaining every other factor and the same tail condition. -/
theorem take (a : R) :
    ∀ k u, s.Ends (d.factors k u) →
    (∀ b, b ∈ k → b ≠ a) ∨
    (∃ r, (∀ x, count x k = unitCount x a + count x r) ∧
      s.Ends (d.factors r (d.step a u)))
  | [], _, _ => .inl (fun _ p => nomatch p)
  | b::k, u, h =>
    match (inferInstance : Decidable (b = a)) with
    | .isTrue e => .inr ⟨k,fun x => congrArg (fun z => unitCount x z + count x k) e,
      (congrArg (fun z => s.Ends (d.factors k (d.step z u))) e) ▸ h⟩
    | .isFalse ne =>
      match take a k (d.step b u) h with
      | .inl miss => .inl (fun x hx => match hx with
        | .head _ => ne
        | .tail _ t => miss x t)
      | .inr ⟨r,e,w⟩ =>
        let eq := fun j => d.commute a b (u j) (u (j+1)) (u (j+1+1))
        .inr ⟨b::r,fun x => (congrArg (unitCount x b + ·) (e x)).trans
            (Nat.add_left_comm _ _ _),
          transport w (d.congrFactors r (d.step a (d.step b u)) (d.step b (d.step a u)) eq)⟩

theorem lowerBound : ∀ l u, d.Tight l u → ∀ k, s.Ends (d.factors k u) →
    ∀ x, count x l ≤ count x k
  | [], _, _, _, _, _ => Nat.zero_le _
  | a::l, u, t, k, h, x =>
    match d.take a k u h with
    | .inl ne => False.elim (d.missing t h ne)
    | .inr ⟨r,e,w⟩ =>
      Nat.le_trans
        (Nat.add_le_add_left (lowerBound l (d.step a u) t.2 r w x) (unitCount x a))
        (Nat.le_of_eq (e x).symm)

end LinearFactor
end Count

/-- The root parameters are nonzero. For a complex Euler factor, geom a
is n ↦ a^n with the chosen nonzero constant term. -/
structure Euler (d : LinearFactor s R) where
  one : A
  geom : R → Nat → A
  head : ∀ a, geom a 0 = one
  nonzero : ∀ a n, geom a n ≠ s.zero
  geometric : ∀ a n, d.diff a (geom a (n+1)) (geom a n) = s.zero
  monic : ∀ a x, d.diff a x s.zero = x
  cancel : ∀ a x y z, d.diff a x z = d.diff a y z → x = y

namespace LinearFactor
variable (d : LinearFactor s R)

def pad (a : R) (u : Nat → A) : Nat → A
  | 0 => u 0
  | n+1 => d.step a u n

def multiply : List R → (Nat → A) → Nat → A
  | [], u => u
  | a::l, u => multiply l (d.pad a u)

theorem offset : ∀ l u v k, (∀ i, u i = v (i+k)) →
    ∀ n, d.factors l u n = d.multiply l v (n+(k+l.length))
  | [], _, _, _, e, n => e n
  | a::l, u, v, k, e, n =>
    let w : ∀ i, d.step a u i = d.pad a v (i+(k+1)) :=
      fun i =>
        let z := (e (i+1)).trans (congrArg v (Nat.add_right_comm i 1 k))
        (congrArg (fun x => d.diff a x (u i)) z).trans (congrArg (d.diff a _) (e i))
    (offset l (d.step a u) (d.pad a v) (k+1) w n).trans
      (congrArg (fun j => d.multiply l (d.pad a v) (n+j)) (Nat.add_right_comm k 1 l.length))

theorem peelPad : ∀ l u, s.Ends (d.multiply l u) → s.Ends (d.factors l u) :=
  fun l u h =>
    let ⟨N,hN⟩ := h
    ⟨N,fun n => (d.offset l u u 0 (fun _ => rfl) (n+N)).trans
      ((congrArg (d.multiply l u) (Nat.add_right_comm n N (0+l.length))).trans
        (hN (n+(0+l.length))))⟩

end LinearFactor

namespace LinearFactor
variable (d : LinearFactor s R)

theorem restorePad : ∀ l u, s.Ends (d.factors l u) → s.Ends (d.multiply l u) :=
  fun l u h =>
    let ⟨N,hN⟩ := h
    ⟨N+(0+l.length),fun n =>
        (congrArg (d.multiply l u) (Nat.add_assoc n N (0+l.length)).symm).trans
          ((d.offset l u u 0 (fun _ => rfl) (n+N)).symm.trans (hN n))⟩

theorem shiftRule (a : R) (u v : Nat → A) (k : Nat) (e : ∀ i, u i = v (i+k)) :
    ∀ i, d.step a u i = d.step a v (i+k) :=
  fun i =>
    let w := (e (i+1)).trans (congrArg v (Nat.add_right_comm i 1 k))
    (congrArg (fun x => d.diff a x (u i)) w).trans (congrArg (d.diff a _) (e i))

theorem shiftFactors : ∀ l u v k, (∀ i, u i = v (i+k)) →
    ∀ n, d.factors l u n = d.factors l v (n+k)
  | [], _, _, _, e, n => e n
  | a::l, u, v, k, e, n =>
    shiftFactors l _ _ _ (d.shiftRule a u v k e) n

theorem padTight : ∀ l u v k, (∀ i, u i = v (i+k)) →
    d.Tight l v → d.Tight l u
  | [], _, _, k, e, h =>
    let ⟨N,hN⟩ := h
    ⟨N,fun n => (e (n+N)).trans
      ((congrArg _ (Nat.add_right_comm n N k)).trans (hN (n+k)))⟩
  | a::l, u, v, k, e, h =>
    ⟨fun t =>
      let ⟨N,hN⟩ := t
      h.1 ⟨N+k,fun n =>
        (congrArg (d.factors l v) (Nat.add_assoc n N k).symm).trans
          ((d.shiftFactors l u v k e (n+N)).symm.trans (hN n))⟩,
     padTight l _ _ _ (d.shiftRule a u v k e) h.2⟩

end LinearFactor

namespace Euler
variable {d : LinearFactor s R} (g : Euler d)

def delta : Nat → A
  | 0 => g.one
  | _+1 => s.zero

theorem power (a : R) : ∀ i, d.pad a (g.geom a) i = g.delta i
  | 0 => g.head a
  | n+1 => g.geometric a n

include g

theorem unique (a : R) (u v : Nat → A) (h : ∀ n, d.pad a u n = d.pad a v n) :
    ∀ n, u n = v n
  | 0 => h 0
  | n+1 => g.cancel a (u (n+1)) (v (n+1)) (v n)
      ((congrArg (d.diff a (u (n+1))) (unique a u v h n).symm).trans (h (n+1)))

theorem swap (a b : R) (u : Nat → A) : ∀ i,
    d.pad a (d.pad b u) i = d.pad b (d.pad a u) i
  | 0 => rfl
  | 1 =>
    let e := d.commute a b s.zero (u 0) (u 1)
    (congrArg (d.diff a (d.step b u 0)) (g.monic b (u 0)).symm).trans
      (e.trans (congrArg (d.diff b (d.step a u 0)) (g.monic a (u 0))))
  | n+2 => d.commute a b (u n) (u (n+1)) (u (n+1+1))

theorem move (a : R) : ∀ l u v, (∀ i, d.pad a u i = v i) →
    ∀ i, d.pad a (d.multiply l u) i = d.multiply l v i
  | [], _, _, h, i => h i
  | b::l, u, v, h, i =>
    move a l (d.pad b u) (d.pad b v) (fun j => (g.swap a b u j).trans
      (match j with
      | 0 => h 0
      | n+1 =>
        (congrArg (fun x => d.diff b x (d.pad a u n)) (h (n+1))).trans
          (congrArg (d.diff b _) (h n)))) i

private theorem needed (a : R) (l p : List R) (u : Nat → A)
    (h : ∀ i, d.multiply (a::l) u i = d.multiply p g.delta i)
    (ne : ∀ b, b ∈ p → b ≠ a) (endTail : s.Ends (d.factors l u)) : False :=
  let eq := g.unique a (d.multiply l u) (d.multiply p (g.geom a)) (fun i =>
    (g.move a l u (d.pad a u) (fun _ => rfl) i).trans
      ((h i).trans (g.move a p _ _ (g.power a) i).symm))
  let w := d.peelPad p _ (LinearFactor.transport (d.restorePad l u endTail) eq)
  let t : s.Ends (d.step a (g.geom a)) := ⟨0,g.geometric a⟩
  let ⟨N,hN⟩ := d.cancel a p (g.geom a) ne t w
  g.nonzero a (0+N) (hN 0)

/-- The gamma numerator has no root in common with the inverse
polynomial. A single series then witnesses every multiplicity. -/
theorem coprime (p : List R) :
    ∀ l u, (∀ i, d.multiply l u i = d.multiply p g.delta i) →
      (∀ a, a ∈ l → ∀ b, b ∈ p → b ≠ a) → d.Tight l u
  | [], _, h, _ =>
    let f : s.Ends g.delta := ⟨1,fun _ => rfl⟩
    let step : ∀ k v, s.Ends v → s.Ends (d.factors k v) :=
      List.rec (motive := fun k => ∀ v, s.Ends v → s.Ends (d.factors k v))
        (fun _ e => e) (fun a _ ih _ e => ih _ (d.finiteStep a e))
    LinearFactor.transport (d.restorePad p _ (step p _ f)) (fun i => (h i).symm)
  | a::l, u, h, ne =>
    let tight := coprime p l (d.pad a u) h (fun b hb => ne b (.tail _ hb))
    ⟨g.needed a l p u h (ne a (.head _)),
      d.padTight l (d.step a u) (d.pad a u) 1 (fun _ => rfl) tight⟩

theorem divides [DecidableEq R] (l p k : List R) (u : Nat → A)
    (eq : ∀ i, d.multiply l u i = d.multiply p g.delta i)
    (ne : ∀ a, a ∈ l → ∀ b, b ∈ p → b ≠ a)
    (other : s.Ends (d.factors k u)) : ∀ x, count x l ≤ count x k :=
  d.lowerBound l u (g.coprime p l u eq ne) k other

end Euler
end BKN.LocalFactors

#print axioms BKN.LocalFactors.LinearFactor.lowerBound
#print axioms BKN.LocalFactors.Euler.coprime
#print axioms BKN.LocalFactors.Euler.divides
