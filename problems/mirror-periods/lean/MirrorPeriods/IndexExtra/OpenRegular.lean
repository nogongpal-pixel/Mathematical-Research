module

public import MirrorPeriods.IndexExtra.LocalRegular

/-!
# Regular functions over arbitrary opens in cone coordinates
-/

@[expose] public section
namespace MirrorPeriods.Index

open MvPolynomial

variable {n : ℕ}

def freeCone (n : ℕ) : Set (Cone n) := {x | OffPairs x.coord}

/-- Nonvanishing of a polynomial on the punctured cone. -/
def principal (d : ConePoly n) : Set (Cone n) := {x | eval x.coord d ≠ 0}

/-- Zariski opens on the punctured cone. -/
def ConeOpen (s : Set (Cone n)) : Prop :=
  ∀ x ∈ s, ∃ d : ConePoly n, eval x.coord d ≠ 0 ∧ principal d ⊆ s

/-- An ordinary local polynomial fraction, with its equality only required
on the portion of the specified domain where the denominator is nonzero. -/
def FractionAt (s : Set (Cone n)) (a : Cone n → ℂ) (x : Cone n) : Prop :=
  ∃ p q : ConePoly n, eval x.coord q ≠ 0 ∧
    ∀ y ∈ s, eval y.coord q ≠ 0 → a y * eval y.coord q = eval y.coord p

def RegOn (s : Set (Cone n)) (a : Cone n → ℂ) : Prop :=
  ∀ x ∈ s, FractionAt s a x

variable {s t : Set (Cone n)} {a b c : Cone n → ℂ} {x : Cone n} {p q : ConePoly n}

theorem mem_principal : x ∈ principal p ↔ eval x.coord p ≠ 0 := Iff.rfl

theorem principal_mul (p q : ConePoly n) : principal (p*q) = principal p ∩ principal q := by
  ext x
  simp only [Set.mem_inter_iff,mem_principal,map_mul,mul_ne_zero_iff]

theorem coneOpen_univ : ConeOpen (Set.univ : Set (Cone n)) :=
  fun _ _ => ⟨1,by simp,Set.subset_univ _⟩

theorem coneOpen_principal (p : ConePoly n) : ConeOpen (principal p) :=
  fun _ hx => ⟨p,hx,Set.Subset.rfl⟩

theorem ConeOpen.inter (hs : ConeOpen s) (ht : ConeOpen t) : ConeOpen (s ∩ t) := by
  rintro x ⟨hx,hy⟩
  obtain ⟨p,hp,hps⟩ := hs x hx
  obtain ⟨q,hq,hqt⟩ := ht x hy
  refine ⟨p*q,?_,?_⟩
  · rw [map_mul]; exact mul_ne_zero hp hq
  rw [principal_mul]
  exact Set.inter_subset_inter hps hqt

theorem coneOpen_free : ConeOpen (freeCone n) := by
  rintro x ⟨i,hi⟩
  refine ⟨chartPoly i,?_,?_⟩
  · rw [← coneEval_poly,chartPoly_class,coneEval_chart]
    exact hi
  intro y hy
  rw [mem_principal,← coneEval_poly,chartPoly_class,coneEval_chart] at hy
  exact ⟨i,hy⟩

theorem reg_polynomial (s : Set (Cone n)) (p : ConePoly n) :
    RegOn s (fun x => eval x.coord p) := by
  intro x _
  exact ⟨p,1,by simp,fun _ _ _ => by simp⟩

theorem reg_constant (s : Set (Cone n)) (d : ℂ) : RegOn s (fun _ => d) := by
  simpa using reg_polynomial s (C d)

theorem reg_on_free_iff : RegOn (freeCone n) a ↔ LocallyRegular a := Iff.rfl

theorem RegOn.congr (ha : RegOn s a) (he : ∀ x ∈ s, a x = b x) : RegOn s b := by
  intro x hx
  obtain ⟨p,q,hq,h⟩ := ha x hx
  refine ⟨p,q,hq,?_⟩
  intro y hy hqy
  rw [← he y hy,h y hy hqy]

theorem RegOn.mono (ha : RegOn s a) (h : t ⊆ s) : RegOn t a := by
  intro x hx
  obtain ⟨p,q,hq,hp⟩ := ha x (h hx)
  exact ⟨p,q,hq,fun y hy => hp y (h hy)⟩

theorem RegOn.mul (ha : RegOn s a) (hb : RegOn s b) : RegOn s (fun x => a x * b x) := by
  intro x hx
  obtain ⟨p,q,hq,h⟩ := ha x hx
  obtain ⟨r,t,ht,h'⟩ := hb x hx
  refine ⟨p*r,q*t,?_,?_⟩
  · rw [map_mul]; exact mul_ne_zero hq ht
  intro y hy hyt
  rw [map_mul,mul_ne_zero_iff] at hyt
  rw [map_mul,map_mul,← h y hy hyt.1,← h' y hy hyt.2]
  ring

theorem RegOn.add (ha : RegOn s a) (hb : RegOn s b) : RegOn s (fun x => a x + b x) := by
  intro x hx
  obtain ⟨p,q,hq,h⟩ := ha x hx
  obtain ⟨r,t,ht,h'⟩ := hb x hx
  refine ⟨p*t+q*r,q*t,?_,?_⟩
  · rw [map_mul]; exact mul_ne_zero hq ht
  intro y hy hyt
  rw [map_mul,mul_ne_zero_iff] at hyt
  rw [map_mul,map_add,map_mul,map_mul,← h y hy hyt.1,← h' y hy hyt.2]
  ring

/-- A local quotient of regular functions is regular where the denominator
is nonzero. The denominator may vary with the test point. -/
theorem fraction_of_multiple (hx : x ∈ s) (hb : RegOn s b) (hc : RegOn s c)
    (hb' : b x ≠ 0) (he : ∀ y ∈ s, a y * b y = c y) : FractionAt s a x := by
  obtain ⟨p,q,hq,h⟩ := hb x hx
  obtain ⟨r,t,ht,h'⟩ := hc x hx
  refine ⟨r*q*q,p*t*q,?_,?_⟩
  · rw [map_mul,map_mul,← h x hx hq]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hb' hq) ht) hq
  intro y hy hyt
  rw [map_mul,map_mul,mul_ne_zero_iff,mul_ne_zero_iff] at hyt
  simp only [map_mul,← h y hy hyt.2,← h' y hy hyt.1.2,← he y hy]
  ring

/-- Local regularity can be tested on a cover by principal opens. -/
theorem fraction_of_principal (hd : eval x.coord p ≠ 0)
    (ha : FractionAt (s ∩ principal p) a x) : FractionAt s a x := by
  obtain ⟨q,t,ht,h⟩ := ha
  refine ⟨q*p,t*p,?_,?_⟩
  · rw [map_mul]; exact mul_ne_zero ht hd
  intro y hy hyt
  rw [map_mul,mul_ne_zero_iff] at hyt
  rw [map_mul,map_mul,← mul_assoc,h y ⟨hy,hyt.2⟩ hyt.1]

noncomputable def translatePoly (f : Coord n → ℂˣ) : ConePoly n →+* ConePoly n :=
  eval₂Hom C (fun i => C (f i : ℂ) * X i)

theorem eval_translatePoly (f : Coord n → ℂˣ) (v : Ambient n) (p : ConePoly n) :
    eval v (translatePoly f p) = eval (translate f v) p := by
  have h : (eval v).comp (translatePoly f) = eval (translate f v) := by
    ext i <;> simp [translatePoly,translate]
  exact DFunLike.congr_fun h p

theorem RegOn.translate {F : Cone n → Cone n} {f : Coord n → ℂˣ}
    (ha : RegOn t a) (hf : ∀ x, (F x).coord = translate f x.coord)
    (hs : Set.MapsTo F s t) : RegOn s (fun x => a (F x)) := by
  intro x hx
  obtain ⟨p,q,hq,h⟩ := ha (F x) (hs hx)
  refine ⟨translatePoly f p,translatePoly f q,?_,?_⟩
  · rw [eval_translatePoly,← hf x]
    exact hq
  intro y hy hqy
  rw [eval_translatePoly,← hf y] at hqy
  rw [eval_translatePoly,eval_translatePoly,← hf y,h (F y) (hs hy) hqy]

end MirrorPeriods.Index
