/-
Model ID: GPT-6 (exact ID unavailable)
Laurent series cut by an integral height. The pivot row is in ℕ after
shifting a common lower bound. Y labels the transverse monomials.
-/
namespace BKN.Slice

structure Coeff (R : Type) where
  zero : R
  sub : R → R → R
  sub00 : sub zero zero = zero
  cancel : ∀ {x y}, sub x y = zero → x = y

variable {R Y : Type}
abbrev Array2 (R Y : Type) := Nat → Y → R

namespace Coeff
variable (s : Coeff R)

structure Shift (Y : Type) where
  prior : Y → Y
  forward : Y → Y
  undo : ∀ y, forward (prior y) = y
  scale : R → R
  scaleZero : scale s.zero = s.zero

def finiteRow (f : Y → R) := ∃ L : List Y, ∀ y, (y ∈ L → False) → f y = s.zero
def poly (f : Array2 R Y) :=
  (∀ i, s.finiteRow (f i)) ∧ ∃ N, ∀ i, N ≤ i → ∀ y, f i y = s.zero

def prev (f : Array2 R Y) : Nat → Nat → Y → R
  | 0, i => f i
  | _+1, 0 => fun _ => s.zero
  | r+1, i+1 => prev f r i

def factor (a : s.Shift Y) (r : Nat) (f : Array2 R Y) : Array2 R Y :=
  fun i y => s.sub (f i y) (a.scale (s.prev f r i (a.prior y)))

/-- Each delay in this list is stored as r-1 and is strictly positive. -/
def pos : List (s.Shift Y × Nat) → Array2 R Y → Array2 R Y
  | [], f => f
  | (a,r)::as, f => s.factor a (r+1) (pos as f)

def flat : List (s.Shift Y) → Array2 R Y → Array2 R Y
  | [], f => f
  | a::as, f => s.factor a 0 (flat as f)

def cut (s : Coeff R) (k : Nat) (f : Array2 R Y) : Array2 R Y :=
  fun i y => if i = k then f i y else s.zero

private theorem mapped (g : Y → Y) {y : Y} {l : List Y} (h : y ∈ l) :
    g y ∈ l.map g :=
  List.Mem.rec (motive := fun xs _ => g y ∈ xs.map g)
    (fun _ => List.Mem.head _) (fun _ _ _ ih => List.Mem.tail _ ih) h

private theorem append (a : s.Shift Y) (f g : Y → R)
    (hf : s.finiteRow f) (hg : s.finiteRow g) :
    s.finiteRow (fun y => s.sub (f y) (a.scale (g (a.prior y)))) :=
  let ⟨u,hu⟩ := hf
  let ⟨v,hv⟩ := hg
  ⟨u ++ v.map a.forward, fun y h =>
    let z := hu y (fun p => h (List.mem_append_left _ p))
    let w := hv (a.prior y) (fun p => h (List.mem_append_right u
      (a.undo y ▸ mapped a.forward p)))
    (congrArg (fun x => s.sub x (a.scale (g (a.prior y)))) z).trans
      ((congrArg (s.sub s.zero) ((congrArg a.scale w).trans a.scaleZero)).trans s.sub00)⟩

private theorem recover (a : s.Shift Y) (f g : Y → R)
    (hp : s.finiteRow (fun y => s.sub (f y) (a.scale (g (a.prior y)))))
    (hg : s.finiteRow g) : s.finiteRow f :=
  let ⟨u,hu⟩ := hp
  let ⟨v,hv⟩ := hg
  ⟨u ++ v.map a.forward, fun y h =>
    let z := hu y (fun p => h (List.mem_append_left _ p))
    let w := hv (a.prior y) (fun p => h (List.mem_append_right u
      (a.undo y ▸ mapped a.forward p)))
    (s.cancel z).trans ((congrArg a.scale w).trans a.scaleZero)⟩

private theorem zeroRow : s.finiteRow (fun _ : Y => s.zero) := ⟨[], fun _ _ => rfl⟩

private theorem previous (f : Array2 R Y) :
    ∀ r i, (∀ j, j ≤ i → s.finiteRow (f j)) → s.finiteRow (s.prev f r i)
  | 0, i, h => h i (Nat.le_refl _)
  | _+1, 0, _ => s.zeroRow
  | r+1, i+1, h => previous f r i (fun j hj => h j (Nat.le.step hj))

private theorem peel (a : s.Shift Y) (r : Nat) (f : Array2 R Y)
    (p : ∀ i, s.finiteRow (s.factor a (r+1) f i)) :
    ∀ i j, j ≤ i → s.finiteRow (f j)
  | 0, _, h => (Nat.eq_zero_of_le_zero h).symm ▸
      s.recover a (f 0) (s.prev f (r+1) 0) (p 0) s.zeroRow
  | i+1, j, h =>
    let ih := peel a r f p i
    (Nat.lt_or_eq_of_le h).elim
      (fun lt => ih j (Nat.le_of_succ_le_succ lt))
      (fun eq => eq.symm ▸ s.recover a (f (i+1)) (s.prev f (r+1) (i+1))
        (p (i+1)) (s.previous f r i ih))

theorem extract (f : Array2 R Y) : ∀ as : List (s.Shift Y × Nat),
    (∀ i, s.finiteRow (s.pos as f i)) → ∀ i, s.finiteRow (f i)
  | [], h => h
  | (a,r)::as, h => extract f as (fun i => s.peel a r (s.pos as f) h i i (Nat.le_refl _))

private theorem delay (f : Array2 R Y) (N : Nat) (h : ∀ i, N ≤ i → ∀ y, f i y = s.zero) :
    ∀ r i, N+r ≤ i → ∀ y, s.prev f r i y = s.zero
  | 0, i, hi => h i hi
  | _+1, 0, _ => fun _ => rfl
  | r+1, i+1, hi => delay f N h r i (Nat.le_of_succ_le_succ hi)

private theorem addFactor (a : s.Shift Y) (r : Nat) (f : Array2 R Y) (h : s.poly f) :
    s.poly (s.factor a r f) :=
  let ⟨N,e⟩ := h.2
  ⟨fun i => s.append a (f i) (s.prev f r i) (h.1 i)
      (s.previous f r i (fun j _ => h.1 j)),
    N+r, fun i hi y =>
      let z := e i (Nat.le_trans (Nat.le_add_right N r) hi) y
      let w := s.delay f N e r i hi (a.prior y)
      (congrArg (fun x => s.sub x (a.scale (s.prev f r i (a.prior y)))) z).trans
        ((congrArg (s.sub s.zero) ((congrArg a.scale w).trans a.scaleZero)).trans s.sub00)⟩

private theorem rebuild (f : Array2 R Y) (h : s.poly f) :
    ∀ as : List (s.Shift Y × Nat), s.poly (s.pos as f)
  | [] => h
  | (a,r)::as => s.addFactor a (r+1) (s.pos as f) (rebuild f h as)

private theorem cutHere (f : Array2 R Y) (k : Nat) :
    ∀ bs : List (s.Shift Y), ∀ y, s.flat bs (s.cut k f) k y = s.flat bs f k y
  | [], _ => if_pos rfl
  | a::bs, y =>
    let ih := cutHere f k bs
    (congrArg (fun x => s.sub x (a.scale (s.flat bs (s.cut k f) k (a.prior y)))) (ih y)).trans
      (congrArg (fun x => s.sub (s.flat bs f k y) (a.scale x)) (ih (a.prior y)))

private theorem cutAway (f : Array2 R Y) (k i : Nat) (e : i ≠ k) :
    ∀ bs : List (s.Shift Y), ∀ y, s.flat bs (s.cut k f) i y = s.zero
  | [], _ => if_neg e
  | a::bs, y =>
    let ih := cutAway f k i e bs
    (congrArg (fun x => s.sub x (a.scale (s.flat bs (s.cut k f) i (a.prior y)))) (ih y)).trans
      ((congrArg (s.sub s.zero) ((congrArg a.scale (ih (a.prior y))).trans a.scaleZero)).trans
        s.sub00)

theorem preserve (as out : List (s.Shift Y × Nat)) (bs : List (s.Shift Y))
    (f : Array2 R Y) (k : Nat) (h : s.poly (s.pos as (s.flat bs f))) :
    s.poly (s.pos out (s.flat bs (s.cut k f))) :=
  let ⟨u,hu⟩ := s.extract (s.flat bs f) as h.1 k
  let here : s.finiteRow (s.flat bs (s.cut k f) k) :=
    ⟨u, fun y h' => (s.cutHere f k bs y).trans (hu y h')⟩
  s.rebuild (s.flat bs (s.cut k f))
    ⟨fun i => Decidable.byCases (p := i = k)
        (fun e => e.symm ▸ here)
        (fun e => ⟨[], fun y _ => s.cutAway f k i e bs y⟩),
      k+1, fun i hi => s.cutAway f k i (fun e => Nat.not_succ_le_self k (e ▸ hi)) bs⟩ out

end Coeff
end BKN.Slice
#print axioms BKN.Slice.Coeff.preserve
