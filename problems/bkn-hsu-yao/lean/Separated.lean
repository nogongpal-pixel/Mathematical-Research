/-
Model ID: GPT-6 (exact ID unavailable)
A central denominator whose reduction is a nonzero power series acts
injectively on any separated filtered module. Everything is coefficientwise.
-/
namespace BKN.Separated
variable {R A : Type}

structure Filter (R A : Type) where
  zero : A
  plus : A → A → A
  act : R → A → A
  atDepth : Nat → A → Prop
  start : ∀ x, atDepth 0 x
  separated : ∀ x, (∀ n, atDepth n x) → x = zero
  add : ∀ n x y, atDepth n x → atDepth n y → atDepth n (plus x y)
  cancelLeft : ∀ n x y, atDepth n x → atDepth n (plus x y) → atDepth n y
  cancelRight : ∀ n x y, atDepth n y → atDepth n (plus x y) → atDepth n x
  zeroMem : ∀ n, atDepth n zero
  stable : ∀ n a x, atDepth n x → atDepth n (act a x)

namespace Filter
variable (s : Filter R A)

def sum (f : Nat → A) : Nat → A
  | 0 => s.zero
  | k+1 => s.plus (sum f k) (f k)

def mul (d : Nat → R) (f : Nat → A) (k : Nat) :=
  s.sum (fun i => s.act (d i) (f (k-i))) (k+1)

structure Pivot (d : Nat → R) (r : Nat) : Prop where
  small : ∀ i, i < r → ∀ n x, s.atDepth n x → s.atDepth (n+1) (s.act (d i) x)
  unit : ∀ n x, s.atDepth n (s.act (d r) x) → s.atDepth n x

private theorem sums (f : Nat → A) (n : Nat) :
    ∀ k, (∀ i, i < k → s.atDepth n (f i)) → s.atDepth n (s.sum f k)
  | 0, _ => s.zeroMem n
  | k+1, h => s.add n _ _ (sums f n k (fun i hi => h i (Nat.lt_succ_of_lt hi)))
      (h k (Nat.lt_succ_self k))

private theorem isolate (f : Nat → A) (n r : Nat) :
    ∀ k, r < k → (∀ i, i < k → i ≠ r → s.atDepth n (f i)) →
    s.atDepth n (s.sum f k) → s.atDepth n (f r)
  | 0, h, _, _ => False.elim (Nat.not_lt_zero _ h)
  | k+1, hr, h, a =>
    match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr) with
    | .inl e =>
      isolate f n r k e (fun i hi => h i (Nat.lt_succ_of_lt hi))
        (s.cancelRight n (s.sum f k) (f k)
          (h k (Nat.lt_succ_self k) (Nat.ne_of_gt e)) a)
    | .inr e =>
      e.symm ▸ s.cancelLeft n (s.sum f k) (f k)
        (s.sums f n k (fun i hi => h i (Nat.lt_succ_of_lt hi)
          (fun eq => Nat.ne_of_lt hi (eq.trans e)))) a

variable {d : Nat → R} {r : Nat} {f : Nat → A}

private theorem undo : ∀ r k : Nat, r+k-r = k
  | 0, k => (congrArg (fun x => x - 0) (Nat.zero_add k)).trans (Nat.sub_zero k)
  | r+1, k => (congrArg (fun x => x - (r+1)) (Nat.succ_add r k)).trans
      ((Nat.succ_sub_succ_eq_sub (r+k) r).trans (undo r k))

private theorem restore : ∀ m i : Nat, i ≤ m → i + (m-i) = m
  | m, 0, _ => (Nat.zero_add _).trans (Nat.sub_zero m)
  | 0, i+1, h => False.elim (Nat.not_lt_zero i h)
  | m+1, i+1, h =>
    (congrArg ((i+1) + ·) (Nat.succ_sub_succ_eq_sub m i)).trans
      ((Nat.succ_add i _).trans (congrArg Nat.succ (restore m i (Nat.le_of_succ_le_succ h))))

/-- Strip one copy of the maximal ideal. In degree r+j, an index below
r improves depth, and an index above r only uses a coefficient before j. -/
private theorem advance (p : s.Pivot d r) (n : Nat)
    (h : ∀ j, s.atDepth n (f j)) (c : ∀ j, s.atDepth (n+1) (s.mul d f j)) :
    ∀ j, s.atDepth (n+1) (f j) :=
  fun j => Nat.strongRecOn (motive := fun j => s.atDepth (n+1) (f j)) j
    (fun k earlier =>
      let q (i : Nat) := s.act (d i) (f (r+k-i))
      let off : ∀ i, i < r+k+1 → i ≠ r → s.atDepth (n+1) (q i) :=
        fun i hi ne => match Nat.lt_trichotomy i r with
        | .inl g => p.small i g n _ (h _)
        | .inr (.inl g) => False.elim (ne g)
        | .inr (.inr g) =>
          let lt : r+k-i < k := Nat.lt_of_add_lt_add_left
            (Nat.lt_of_lt_of_le (Nat.add_lt_add_right g (r+k-i))
              (Nat.le_of_eq (restore _ _ (Nat.le_of_lt_succ hi))))
          s.stable _ _ _ (earlier _ lt)
      let t := s.isolate q (n+1) r (r+k+1)
        (Nat.lt_succ_of_le (Nat.le_add_right r k)) off (c (r+k))
      let w := p.unit (n+1) (f (r+k-r)) t
      undo r k ▸ w)

theorem injective (p : s.Pivot d r) (c : ∀ k, s.mul d f k = s.zero) :
    ∀ j, f j = s.zero :=
  let go : ∀ n j, s.atDepth n (f j) :=
    Nat.rec (motive := fun n => ∀ j, s.atDepth n (f j))
      (fun j => s.start (f j))
      (fun n h => s.advance p n h (fun k => (c k).symm ▸ s.zeroMem (n+1)))
  fun j => s.separated _ (fun n => go n j)

end Filter

/-- A presentation N → P → A with injective first map and cokernel
projection. The chosen lift is needed on the kernel only. The filters
on N and P are used only for their coefficientwise operations. -/
structure Test {N P : Type} (u : Filter R N) (v : Filter R P) (w : Filter R A) where
  embed : N → P
  detect : ∀ m n, embed m = embed n → m = n
  project : P → A
  vanish : ∀ n, project (embed n) = w.zero
  lift : P → N
  recover : ∀ x, project x = w.zero → embed (lift x) = x
  emZero : embed u.zero = v.zero
  emPlus : ∀ x y, embed (u.plus x y) = v.plus (embed x) (embed y)
  emAct : ∀ a x, embed (u.act a x) = v.act a (embed x)
  prZero : project v.zero = w.zero
  prPlus : ∀ x y, project (v.plus x y) = w.plus (project x) (project y)
  prAct : ∀ a x, project (v.act a x) = w.act a (project x)

variable {N P : Type}
variable {u : Filter R N} {v : Filter R P} {w : Filter R A}

private theorem mapSum (h : N → P) (hz : h u.zero = v.zero)
    (ha : ∀ x y, h (u.plus x y) = v.plus (h x) (h y)) (x : Nat → N) (y : Nat → P)
    (he : ∀ i, h (x i) = y i) : ∀ k, h (u.sum x k) = v.sum y k
  | 0 => hz
  | k+1 => (ha _ _).trans
      ((congrArg (fun a => v.plus a (h (x k))) (mapSum h hz ha x y he k)).trans
        (congrArg (v.plus _) (he k)))

namespace Test
variable (t : Test u v w)
/-- If d·y is the image of the numerator x, y lifts coefficientwise
and the lift cancels d in the original module. No flatness is used. -/
theorem saturate {d : Nat → R} {r : Nat} (p : w.Pivot d r)
    (x : Nat → N) (y : Nat → P) (eq : ∀ k, v.mul d y k = t.embed (x k)) :
    (∀ j, t.embed (t.lift (y j)) = y j) ∧
    ∀ k, u.mul d (fun j => t.lift (y j)) k = x k :=
  let off : ∀ j, t.project (y j) = w.zero :=
    w.injective (f := fun j => t.project (y j)) p
      (fun k =>
        let e : t.project (v.mul d y k) =
            w.mul d (fun j => t.project (y j)) k :=
          mapSum t.project t.prZero t.prPlus _ _
            (fun i => t.prAct (d i) (y (k-i))) (k+1)
        e.symm.trans ((congrArg t.project (eq k)).trans (t.vanish (x k))))
  let liftEq := fun j => t.recover (y j) (off j)
  ⟨liftEq, fun k => t.detect _ _
    (Eq.trans (mapSum t.embed t.emZero t.emPlus _ _
      (fun i => (t.emAct (d i) (t.lift (y (k-i)))).trans
        (congrArg (v.act (d i)) (liftEq (k-i)))) (k+1)) (eq k))⟩

end Test
end BKN.Separated
#print axioms BKN.Separated.Filter.injective
#print axioms BKN.Separated.Test.saturate
