/-
Model ID: GPT-6 (exact ID unavailable)
For each root one can use a different span of rows. No common
bound on the degrees of their polynomial parts is required.
-/
import Semisimple
namespace BKN.LocalFactors
variable {A R : Type} {s : Anchored.Ops A}

namespace LinearFactor
variable (d : LinearFactor s R) [DecidableEq R]


private theorem stripBound (x : R) (y : R) (a b : Nat)
    (e : unitCount x y + a ≤ unitCount x y + b) : a ≤ b :=
  match (inferInstance : Decidable (x = y)) with
  | .isFalse u =>
    let z : ∀ n, unitCount x y + n = n :=
      fun n => (congrArg (· + n) (show unitCount x y = 0 from if_neg u)).trans (Nat.zero_add _)
    Nat.le_trans (Nat.le_of_eq (z a).symm) (Nat.le_trans e (Nat.le_of_eq (z b)))
  | .isTrue u =>
    let z : ∀ n, unitCount x y + n = n+1 :=
      fun n => (congrArg (· + n) (show unitCount x y = 1 from if_pos u)).trans (Nat.add_comm _ _)
    Nat.le_of_succ_le_succ
      (Nat.le_trans (Nat.le_of_eq (z a).symm) (Nat.le_trans e (Nat.le_of_eq (z b))))

theorem extend : ∀ (l k : List R) u, (∀ x, count x k ≤ count x l) →
    d.Clear k u → d.Clear l u
  | [], [], _, _, h => h
  | [], a::l, _, e, _ => False.elim (Nat.not_le_of_lt (present a l) (e a))
  | a::l, k, u, e, h =>
    match d.take a k u h with
    | .inl ne =>
      let w := fun x =>
        match (inferInstance : Decidable (x = a)) with
        | .isTrue eq => Nat.le_trans (Nat.le_of_eq
            ((congrArg (fun z => count z k) eq).trans (absent a k ne))) (Nat.zero_le (count x l))
        | .isFalse nx => Nat.le_trans (e x)
            (Nat.le_of_eq ((congrArg (· + count x l) (show unitCount x a = 0 from if_neg nx)).trans
              (Nat.zero_add _)))
      let z := transport (d.finiteStep a (show s.Ends (d.factors k u) from h))
          (d.move a k u (d.step a u) (fun _ => rfl))
      extend l k (d.step a u) w z
    | .inr ⟨r,z,w⟩ => extend l r (d.step a u)
        (fun x => stripBound x a _ _ (Nat.le_trans (Nat.le_of_eq (z x).symm) (e x))) w



def other (x : R) : List R → List R
  | [] => []
  | a::l => if x = a then other x l else a :: other x l

theorem misses (x : R) : ∀ k, ∀ b, b ∈ other x k → b ≠ x
  | [], _, h => nomatch h
  | a::l, b, h =>
    match (inferInstance : Decidable (x = a)) with
    | .isTrue e =>
      misses x l b ((congrArg (fun z => b ∈ z) (show other x (a::l) = other x l from if_pos e)) ▸ h)
    | .isFalse e =>
      let w : b ∈ a::other x l := (show other x (a::l) = a::other x l from if_neg e) ▸ h
      let nh : ∀ c, c ∈ a::other x l → c ≠ x :=
        fun c j => match j with
          | .head _ => fun r => e r.symm
          | .tail _ v => misses x l c v
      nh b w

theorem listed (x y : R) (ne : y ≠ x) : ∀ k, count y (other x k) = count y k
  | [] => rfl
  | a::l =>
    match (inferInstance : Decidable (x = a)) with
    | .isTrue e =>
      let m : unitCount y a = 0 := if_neg (fun z => ne (z.trans e.symm))
      (congrArg (count y) (show other x (a::l) = other x l from if_pos e)).trans
        ((listed x y ne l).trans ((Nat.zero_add _).symm.trans
          (congrArg (· + count y l) m.symm)))
    | .isFalse e =>
      (congrArg (count y) (show other x (a::l) = a::other x l from if_neg e)).trans
        (congrArg (unitCount y a + ·) (listed x y ne l))

omit [DecidableEq R] in
theorem concat : ∀ (l k : List R) u, ∀ j,
    d.factors (l++k) u j = d.factors k (d.factors l u) j
  | [], _, _, _ => rfl
  | a::l,k,u,j => concat l k (d.step a u) j

theorem onePole {k l : List R} {u : Nat → A} (x : R)
    (le : count x k ≤ count x l) (h : d.Clear k u) :
    d.Regular (d.factors l u) x :=
  let w := other x k
  let large : ∀ y, count y k ≤ count y (l++w) :=
    fun y =>
      let up : count y k ≤ count y l + count y w :=
        match (inferInstance : Decidable (y = x)) with
        | .isTrue e => Nat.le_trans
            (show count y k ≤ count y l from e.symm ▸ le) (Nat.le_add_right _ _)
        | .isFalse e => Nat.le_trans (Nat.le_of_eq (listed x y e k).symm) (Nat.le_add_left _ _)
      Nat.le_trans up (Nat.le_of_eq (countAppend y l w).symm)
  ⟨w,misses x k,transport (d.extend (l++w) k u large h) (d.concat l w u)⟩

omit [DecidableEq R] in
private theorem split (y : R) : ∀ k l : List R, y ∈ k++l → y ∈ k ∨ y ∈ l
  | [],_,h => .inr h
  | a::k,l,h => match h with
    | .head _ => .inl (.head _)
    | .tail _ z => (split y k l z).imp_left (fun m => .tail a m)

theorem regularSum (ad : d.Additive) {x : R} {u v : Nat → A}
    (h : d.Regular u x) (g : d.Regular v x) :
    d.Regular (fun n => s.add (u n) (v n)) x :=
  let ⟨k,e,a⟩ := h
  let ⟨l,p,b⟩ := g
  let m := fun y => (countAppend y k l).symm
  let left := d.extend (k++l) k u (fun y =>
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (m y))) a
  let right := d.extend (k++l) l v (fun y =>
    Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq (m y))) b
  ⟨k++l,fun y z => (split y k l z).elim (e y) (p y),d.sum ad (k++l) left right⟩


omit [DecidableEq R] in
theorem swapList : ∀ (l k : List R) u, ∀ j,
    d.factors k (d.factors l u) j = d.factors l (d.factors k u) j
  | [],_,_,_ => rfl
  | a::l,k,u,j =>
    (swapList l k (d.step a u) j).trans
      (d.congrFactors l _ _ (fun n =>
        (d.move a k u (d.step a u) (fun _ => rfl) n).symm) j)

omit [DecidableEq R] in
theorem regularTransport {u v : Nat → A} {x : R} (h : d.Regular u x)
    (e : ∀ n, u n = v n) : d.Regular v x :=
  let ⟨k,m,z⟩ := h
  ⟨k,m,transport z (d.congrFactors k u v e)⟩

omit [DecidableEq R] in
theorem allAt (point : R) (l : List R) (u : Nat → A)
    (each : ∀ x, d.Regular (d.factors l u) x) : d.Clear l u :=
  let ⟨k,_,z⟩ := each point
  d.finite ⟨k,z⟩ each

end LinearFactor

/-- A scalar is absorbed in a row, as when one changes a covector. -/
inductive Sum (s : Anchored.Ops A) (P : (Nat → A) → Prop) : (Nat → A) → Prop
  | finite {f} (h : s.Ends f) : Sum s P f
  | input {f} (h : P f) : Sum s P f
  | plus {f g} : Sum s P f → Sum s P g → Sum s P (fun n => s.add (f n) (g n))
  | same {f g} : (∀ n, f n = g n) → Sum s P f → Sum s P g

namespace LinearFactor
variable {d : LinearFactor s R} [DecidableEq R]

theorem fromSum (ad : d.Additive) (l : List R) (x : R) {u : Nat → A}
    (h : Sum s (fun v => ∃ k, count x k ≤ count x l ∧ d.Clear k v) u) :
    d.Regular (d.factors l u) x :=
  Sum.rec (motive := fun v _ => d.Regular (d.factors l v) x)
    (fun z => ⟨[],(fun _ p => nomatch p),d.compact l _ z⟩)
    (fun ⟨_,le,c⟩ => d.onePole x le c)
    (fun _ _ hf hg => d.regularTransport (d.regularSum ad hf hg)
      (fun n => (d.sumRule ad l _ _ _ (fun _ => rfl) n).symm))
    (fun e _ hf => d.regularTransport hf (d.congrFactors l _ _ e)) h

theorem filters (point : R) (ad : d.Additive) (l : List R) (u : Nat → A)
    (h : ∀ x, Sum s (fun v => ∃ k, count x k ≤ count x l ∧ d.Clear k v) u) :
    d.Clear l u :=
  d.allAt point l u (fun x => fromSum ad l x (h x))

end LinearFactor


structure SeriesLaw (d : LinearFactor s R) extends Euler d where
  next : R → A → A → A
  solve : ∀ a z t, d.diff a (next a z t) t = z
  homogeneous : ∀ a r y z, d.diff a (s.mul r y) (s.mul r z) = s.mul r (d.diff a y z)
  zeroMul : ∀ z, s.mul s.zero z = s.zero
  reflect : ∀ r, r ≠ s.zero → ∀ z, s.mul r z = s.zero → z = s.zero

namespace SeriesLaw
variable {d : LinearFactor s R} (g : SeriesLaw d)

def divide (a : R) (v : Nat → A) : Nat → A
  | 0 => v 0
  | n+1 => g.next a (v (n+1)) (divide a v n)

theorem result (a : R) (v : Nat → A) : ∀ n, d.pad a (g.divide a v) n = v n
  | 0 => rfl
  | n+1 => g.solve a (v (n+1)) _

def inv : List R → Nat → A
  | [] => g.toEuler.delta
  | a::l => g.divide a (inv l)

theorem congrMul : ∀ l u v, (∀ i, u i = v i) →
    ∀ i, d.multiply l u i = d.multiply l v i
  | [],_,_,h,_ => h _
  | a::l,u,v,h,n => congrMul l (d.pad a u) (d.pad a v)
      (fun j => match j with
        | 0 => h 0
        | i+1 => (congrArg (fun y => d.diff a y (u i)) (h (i+1))).trans
            (congrArg (d.diff a _) (h i))) n

theorem unroll : ∀ l i, d.multiply l (g.inv l) i = g.toEuler.delta i
  | [],_ => rfl
  | a::l,i => (congrMul l _ _ (g.result a (g.inv l)) i).trans (unroll l i)

theorem sharp (l : List R) : d.Tight l (g.inv l) :=
  g.toEuler.coprime [] l _ (g.unroll l) (fun _ _ _ h => nomatch h)

include g

theorem applyScale (z : A) : ∀ l u i,
    d.factors l (fun n => s.mul z (u n)) i = s.mul z (d.factors l u i)
  | [],_,_ => rfl
  | a::l,u,i =>
    let eq := fun n => g.homogeneous a z (u (n+1)) (u n)
    (d.congrFactors l _ _ eq i).trans (applyScale z l (d.step a u) i)

theorem scaleClear {u} {l : List R} (z : A) (h : d.Clear l u) :
    d.Clear l (fun n => s.mul z (u n)) :=
  let ⟨N,hN⟩ := h
  ⟨N,fun n => (g.applyScale z l u _).trans
    ((congrArg (s.mul z) (hN n)).trans (s.mulZero z))⟩

theorem scaleReflect {u} {l : List R} {z : A} (nz : z ≠ s.zero)
    (h : d.Clear l (fun n => s.mul z (u n))) : d.Clear l u :=
  let ⟨N,hN⟩ := h
  ⟨N,fun n => g.reflect z nz _ ((g.applyScale z l u _).symm.trans (hN n))⟩

omit g in
def power (x : R) : Nat → List R
  | 0 => []
  | n+1 => x :: power x n

variable [DecidableEq R]
omit g in
theorem many (x : R) : ∀ n, count x (power x n) = n
  | 0 => rfl
  | n+1 =>
    let w : unitCount x x = 1 := if_pos rfl
    (congrArg (· + count x (power x n)) w).trans
      ((congrArg (1 + ·) (many x n)).trans (Nat.add_comm _ _))

omit g [DecidableEq R] in
private theorem all (x : R) : ∀ n, ∀ z, z ∈ power x n → z = x
  | 0,_,h => nomatch h
  | n+1,z,h => match h with
    | .head _ => rfl
    | .tail _ e => all x n z e

omit g in
theorem within {x : R} {n : Nat} {k : List R} (h : n ≤ count x k) :
    ∀ z, count z (power x n) ≤ count z k :=
  fun z =>
    match (inferInstance : Decidable (z = x)) with
    | .isTrue e => e.symm ▸ Nat.le_trans (Nat.le_of_eq (many x n)) h
    | .isFalse e =>
      let m := LinearFactor.absent z (power x n)
        (fun b hb eb => e (eb.symm.trans (all x n b hb)))
      Nat.le_trans (Nat.le_of_eq m) (Nat.zero_le _)

def pulse (x : R) (n : Nat) := g.inv (power x n)

theorem reaches (x : R) (n : Nat) (z : A) (k : List R)
    (low : count x k < n → z = s.zero) :
    d.Clear k (fun i => s.mul z (g.pulse x n i)) :=
  match Nat.lt_or_ge (count x k) n with
  | .inl h =>
    d.compact k _ ⟨0,fun i =>
      (congrArg (fun c => s.mul c (g.pulse x n (i+0))) (low h)).trans (g.zeroMul _)⟩
  | .inr h =>
    g.scaleClear z (d.extend k (power x n) _ (within h) (d.allFactors _ _ (g.sharp _)))


theorem forces {x : R} {n : Nat} {z : A} {k : List R}
    (h : d.Clear k (fun i => s.mul z (g.pulse x n i))) (nz : z ≠ s.zero) :
    n ≤ count x k :=
  let p := d.lowerBound (power x n) _ (g.sharp _) k (g.scaleReflect nz h) x
  Nat.le_trans (Nat.le_of_eq (many x n).symm) p

end SeriesLaw


/-- Shells in one fixed coefficient space. The output coefficient H
may include multiplication by a function on the compact quotient. -/
structure Coefficients (V A R I : Type) where
  l : I → List R
  c : I → V → A

namespace Coefficients
variable {V I : Type} (b : Coefficients V A R I) (d : LinearFactor s R)

def Good (f : Nat → V) := ∀ i, d.Clear (b.l i) (fun j => b.c i (f j))

def Preserves (l : List R) (H : V → A) :=
  ∀ f, b.Good d f → d.Clear l (fun j => H (f j))

variable [DecidableEq R]

def Respects (s : Anchored.Ops A) (l : List R) (H : V → A) :=
  ∀ x v, (∀ i, count x (b.l i) ≤ count x l → b.c i v = s.zero) → H v = s.zero

theorem necessary [DecidableEq A] (g : SeriesLaw d)
    (smul : V → A → V) (lc : ∀ i v z, b.c i (smul v z) = s.mul (b.c i v) z)
    (l : List R) (H : V → A) (lh : ∀ v z, H (smul v z) = s.mul (H v) z)
    (p : b.Preserves d l H) : b.Respects s l H :=
  fun x v low =>
    let n := count x l + 1
    let f := fun i => smul v (g.pulse x n i)
    let good : b.Good d f :=
      fun i =>
        let clear := g.reaches x n (b.c i v) (b.l i) (fun h => low i (Nat.le_of_lt_succ h))
        LinearFactor.transport clear (d.congrFactors (b.l i) _ _
          (fun j => (lc i v (g.pulse x n j)).symm))
    let q : d.Clear l (fun i => s.mul (H v) (g.pulse x n i)) :=
      LinearFactor.transport (p f good) (d.congrFactors l _ _
        (fun j => lh v (g.pulse x n j)))
    match (inferInstance : Decidable (H v = s.zero)) with
    | .isTrue h => h
    | .isFalse nz => False.elim (Nat.not_succ_le_self _ (g.forces q nz))

/-- Closure under pointwise sums and equality. -/
inductive Generated (s : Anchored.Ops A) (P : (V → A) → Prop) : (V → A) → Prop
  | zero (f) (z : ∀ a, f a = s.zero) : Generated s P f
  | input {f} (h : P f) : Generated s P f
  | plus {f g} : Generated s P f → Generated s P g → Generated s P (fun v => s.add (f v) (g v))
  | same {f g} : (∀ v, f v = g v) → Generated s P f → Generated s P g

def Costs (x : R) (l : List R) (H : V → A) :=
  ∃ i, count x (b.l i) ≤ count x l ∧ ∀ v, H v = b.c i v

theorem sufficient (point : R) (ad : d.Additive)
    (l : List R) (H : V → A) (read : ∀ x, Generated s (b.Costs x l) H) :
    b.Preserves d l H :=
  fun f hf => LinearFactor.filters point ad l _ fun x =>
    Generated.rec (motive := fun h _ =>
        Sum s (fun v => ∃ k, count x k ≤ count x l ∧ d.Clear k v) (fun i => h (f i)))
      (fun _ z => .finite ⟨0,fun _ => z _⟩)
      (fun ⟨i,le,e⟩ => .input ⟨_,le,LinearFactor.transport (hf i)
        (d.congrFactors _ _ _ (fun _ => (e _).symm))⟩)
      (fun _ _ u v => .plus u v)
      (fun e _ u => .same (fun _ => e _) u) (read x)

end Coefficients
end BKN.LocalFactors
#print axioms BKN.LocalFactors.LinearFactor.extend
#print axioms BKN.LocalFactors.LinearFactor.onePole
#print axioms BKN.LocalFactors.LinearFactor.filters
#print axioms BKN.LocalFactors.SeriesLaw.sharp
#print axioms BKN.LocalFactors.SeriesLaw.reaches
#print axioms BKN.LocalFactors.SeriesLaw.forces
#print axioms BKN.LocalFactors.Coefficients.necessary
#print axioms BKN.LocalFactors.Coefficients.sufficient
