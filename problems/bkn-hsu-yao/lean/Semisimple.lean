/-
Model ID: GPT-6 (exact ID unavailable)
Recovery of the tempered inverse polynomials from the semisimple
diagonal data, then application to every face in the criterion.
-/
import FaceCriterion

namespace BKN.LocalFactors
variable {R : Type} [DecidableEq R]

theorem countAppend (x : R) : ∀ l r, count x (l++r) = count x l + count x r
  | [], _ => (Nat.zero_add _).symm
  | a::l, r => (congrArg (unitCount x a + ·) (countAppend x l r)).trans
      (Nat.add_assoc _ _ _).symm

private theorem minusLeft : ∀ n a b : Nat, n+a = n+b → a = b
  | 0, a, b, e => (Nat.zero_add a).symm.trans (e.trans (Nat.zero_add b))
  | n+1,a,b,e => minusLeft n a b (Nat.succ.inj
      ((Nat.succ_add n a).symm.trans (e.trans (Nat.succ_add n b))))

private theorem minusRight (n a b : Nat) (w : a+n = b+n) : a = b :=
  minusLeft n a b ((Nat.add_comm n a).trans (w.trans (Nat.add_comm b n)))

namespace Scale
variable (w : Scale R)

/-- The inverse on nonzero parameters is division by q. -/
structure Back where
  inv : R → R
  right : ∀ x, w.q (inv x) = x
  left : ∀ x, inv (w.q x) = x

namespace Back
variable {w} (j : w.Back)

theorem scalar (x a : R) : unitCount x (w.q a) = unitCount (j.inv x) a :=
  match (inferInstance : Decidable (x = w.q a)) with
  | .isTrue h =>
    let e := (congrArg j.inv h).trans (j.left a)
    (show unitCount x (w.q a) = 1 from if_pos h).trans
      (show unitCount (j.inv x) a = 1 from if_pos e).symm
  | .isFalse h =>
    let e : j.inv x ≠ a := fun r => h ((j.right x).symm.trans (congrArg w.q r))
    (show unitCount x (w.q a) = 0 from if_neg h).trans
      (show unitCount (j.inv x) a = 0 from if_neg e).symm

theorem scaled (x : R) : ∀ l : List R, count x (l.map w.q) = count (j.inv x) l
  | [] => rfl
  | a::l => (congrArg (· + count x (l.map w.q)) (j.scalar x a)).trans
      (congrArg (unitCount (j.inv x) a + ·) (scaled x l))

end Back

private theorem crossing (x : R) (a b : R) (m : List R) :
    count x (a::m) + unitCount x b = unitCount x a + count x (m++[b]) :=
  (Nat.add_assoc (unitCount x a) (count x m) (unitCount x b)).trans
    (congrArg (unitCount x a + ·) (countAppend x m [b]).symm)

theorem divisor (x : R) : ∀ l, count x (w.base l) + count x (w.num l) =
    count x (den l) + count x (w.raised l)
  | [] => rfl
  | c::l =>
    let a := unitCount x c.a
    let b := unitCount x (w.stop c)
    let m := w.middle c
    let y := count x (w.base l)
    let z := count x (w.num l)
    let p := count x (den l)
    let t := count x (w.raised l)
    (congrArg (· + (b+z)) (countAppend x (c.a::m) _)).trans
      ((Nat.add_add_add_comm (count x (c.a::m)) y b z).trans
        ((congrArg (· + (y+z)) (crossing x c.a (w.stop c) m)).trans
          ((congrArg (a + count x (m++[w.stop c]) + ·) (divisor x l)).trans
            ((Nat.add_add_add_comm a (count x (m++[w.stop c])) p t).trans
              (congrArg (a+p + ·) (countAppend x (m++[w.stop c]) _).symm)))))

theorem smallCount (x : R) (h : w.gain x ≤ w.loss x)
    (l : List (StringBlock R)) (e : ∀ b, b ∈ l → w.Unitary b) :
    count x (w.base l) = count x (den l) + count x (w.raised l) :=
  let z := LinearFactor.absent x (w.num l)
    (fun y hy r => Nat.not_lt_of_le h (Eq.mp
      (congrArg (fun a => w.loss a < w.gain a) r) (w.big l e y hy)))
  (congrArg (count x (w.base l) + ·) z.symm).trans (w.divisor x l)

theorem largeCount (x : R) (h : w.loss x < w.gain x)
    (l : List (StringBlock R)) (e : ∀ b, b ∈ l → w.Unitary b) :
    count x (den l) = 0 :=
  LinearFactor.absent x (den l)
    (fun y hy r => Nat.not_le_of_lt h (Eq.mp
      (congrArg (fun a => w.gain a ≤ w.loss a) r) (w.small l e y hy)))

theorem recover (j : w.Back) (l r : List (StringBlock R))
    (u : ∀ c, c ∈ l → w.Unitary c) (v : ∀ c, c ∈ r → w.Unitary c)
    (same : ∀ x, count x (w.base l) = count x (w.base r)) :
    ∀ x, count x (den l) = count x (den r) :=
  fun x => match Nat.lt_or_ge (w.loss x) (w.gain x) with
    | .inl lt => (w.largeCount x lt l u).trans (w.largeCount x lt r v).symm
    | .inr ge =>
      let back := fun k => (congrArg (count x) (w.diag k).symm).trans (j.scaled x (w.base k))
      let e := (back l).trans ((same (j.inv x)).trans (back r).symm)
      minusRight _ _ _ ((w.smallCount x ge l u).symm.trans
        ((same x).trans ((w.smallCount x ge r v).trans
          (congrArg (count x (den r) + ·) e.symm))))


/-- Equality of divisors of the shifted determinant ratios. -/
def SameGamma (l r : List R) :=
  ∀ x, count x l + count x (r.map w.q) = count x r + count x (l.map w.q)

omit [DecidableEq R] in
private theorem bound (h : R → Nat) : ∀ l : List R,
    ∃ n, ∀ a, a ∈ l → h a ≤ n
  | [] => ⟨0,fun _ g => nomatch g⟩
  | a::l =>
    let ⟨k,g⟩ := bound h l
    ⟨k + h a,fun _ p => match p with
      | .head _ => Nat.le_add_left _ _
      | .tail _ q => Nat.le_trans (g _ q) (Nat.le_add_right _ _)⟩

private theorem circle (j : w.Back) (l r : List R) (e : w.SameGamma l r) :
    ∀ n x, count (w.advance x n) l = count (w.advance x n) r → count x l = count x r
  | 0, _, h => h
  | n+1, x, h =>
    let y := w.advance x n
    let hq : count (w.q y) l = count (w.q y) r := h
    let k := minusLeft _ _ _ ((e (w.q y)).symm.trans
      (congrArg (· + count (w.q y) (r.map w.q)) hq))
    let back := fun m => (j.scaled (w.q y) m).trans (congrArg (fun z => count z m) (j.left y))
    circle j l r e n x ((back l).symm.trans (k.trans (back r)))

def raise (N : Nat) : Scale R where
  q := w.q
  gain := w.gain
  loss := fun x => w.loss x + N
  growth := fun a => (Nat.add_assoc _ _ _).symm.trans
    ((congrArg (· + N) (w.growth a)).trans (Nat.add_assoc _ _ _))

theorem injectGamma (j : w.Back) (l r : List R) (e : w.SameGamma l r) :
    ∀ x, count x l = count x r :=
  let ⟨M,hM⟩ := bound w.gain l
  let ⟨N,hN⟩ := bound w.gain r
  let a := w.raise (M+N)
  let k : a.Back := ⟨j.inv,j.right,j.left⟩
  fun x =>
    let n := a.loss x
    let u := a.advance x (n+1)
    let ge := Nat.le_trans (Nat.le.step (Nat.le_refl n)) (Nat.le_add_left _ (a.gain x))
    let h : M+N < w.gain u :=
      Nat.lt_of_le_of_lt (Nat.le_add_left _ (w.loss u)) (a.beyond n x ge)
    let m := LinearFactor.absent u l (fun b hb t =>
      Nat.not_le_of_lt h (Nat.le_trans (Nat.le_of_eq (congrArg w.gain t.symm))
        (Nat.le_trans (hM b hb) (Nat.le_add_right _ _))))
    let o := LinearFactor.absent u r (fun b hb t =>
      Nat.not_le_of_lt h (Nat.le_trans (Nat.le_of_eq (congrArg w.gain t.symm))
        (Nat.le_trans (hN b hb) (Nat.le_add_left _ _))))
    a.circle k l r e (n+1) x (m.trans o.symm)

end Scale
end BKN.LocalFactors

namespace BKN.Faces.Datum
open BKN.LocalFactors
variable {A R : Type} {s : Anchored.Ops A} {d : LinearFactor s R} [DecidableEq R]
variable (D : Datum d)

def SameDiagonal :=
  ∀ i t r, D.Share i t r → ∀ x, count x (D.scale.base (D.blocks i t)) =
    count x (D.scale.base (D.blocks i r))

theorem equalOfSame (j : D.scale.Back) (u : D.SameDiagonal) : D.EqualFactors :=
  fun i t r h => D.scale.recover j _ _ (D.unitary i t) (D.unitary i r) (u i t r h)

theorem localOfSame {a : WeightPass.System} {b : D.Rows} (j : D.scale.Back)
    (p : D.Interpolation) (e : b.Expansion a) (u : D.SameDiagonal) : D.Locality D.origin :=
  e.sufficient p (D.equalOfSame j u)

theorem localOfRatio {a : WeightPass.System} {b : D.Rows} (j : D.scale.Back)
    (p : D.Interpolation) (e : b.Expansion a)
    (u : ∀ i t r, D.Share i t r → D.scale.SameGamma
      (D.scale.base (D.blocks i t)) (D.scale.base (D.blocks i r))) : D.Locality D.origin :=
  D.localOfSame j p e (fun i t r h => D.scale.injectGamma j _ _ (u i t r h))

end BKN.Faces.Datum

#print axioms BKN.LocalFactors.Scale.recover
#print axioms BKN.LocalFactors.Scale.injectGamma
#print axioms BKN.Faces.Datum.localOfSame
#print axioms BKN.Faces.Datum.localOfRatio
