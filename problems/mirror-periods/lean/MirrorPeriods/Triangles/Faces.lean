module

public import MirrorPeriods.Triangles.Insertion

/-!
# Two boundary families for a fixed difference
-/

@[expose] public section
namespace MirrorPeriods.Triangles

open Multiset

structure Range (a k : ℕ) : Prop where
  pos : 0 < k
  twice : 2*k ≤ a
  square : k^2 ≤ a

variable {a k : ℕ}

theorem in_range (hk : 0 < k) (ha : (k+1)^2 ≤ a) : Range a k := by
  exact ⟨hk, by nlinarith, by nlinarith⟩

theorem Range.lt (w : Range a k) : k < a := by
  have := w.pos
  have := w.twice
  omega

theorem Range.a_pos (w : Range a k) : 0 < a := by
  exact w.pos.trans w.lt

def firstFace (w : Range a k) (z : Full k a) : Pairs a (a+k) :=
  ⟨⟨onePart a w.a_pos,putPart w.pos z.val.val.2 (Nat.add_comm a k)⟩, by
    have he := z.val.property.energy
    rw [z.property, squares_singleton] at he
    have hy := z.val.property.second
    have hx := w.lt
    constructor <;> simp only [onePart, putPart, largest_cons, largest_singleton,
      squares_cons, squares_singleton, Nat.cast_add]
    · nlinarith only [he]
    all_goals omega⟩

def secondFace (w : Range a k) (z : Pairs k a) : Pairs a (a+k) :=
  ⟨⟨z.val.2,putPart w.a_pos z.val.1 rfl⟩, by
    have he := z.property.energy
    have h₁ := top_le z.val.1
    have h₂ := z.property.second
    have hx := w.lt
    constructor <;> simp only [putPart, largest_cons, squares_cons, Nat.cast_add]
    · nlinarith only [he]
    all_goals omega⟩

theorem first_inj (w : Range a k) : Function.Injective (firstFace w) := by
  intro z z' h
  refine Subtype.ext (Pairs.ext (z.property.trans z'.property.symm) ?_)
  exact (cons_inj_right k).mp (Pairs.project h).2

theorem second_inj (w : Range a k) : Function.Injective (secondFace w) := by
  intro z z' h
  exact Pairs.ext ((cons_inj_right a).mp (Pairs.project h).2) (Pairs.project h).1

theorem first_top (w : Range a k) (z : Full k a) :
    largest (firstFace w z).val.1.parts = a := by
  exact largest_singleton a

theorem second_top (w : Range a k) (z : Pairs k a) :
    largest (secondFace w z).val.2.parts = a := by
  exact (largest_cons a _).trans (max_eq_left ((top_le _).trans w.lt.le))

abbrev Faces (a k : ℕ) := Full k a ⊕ Pairs k a

def faces (w : Range a k) : Faces a k → Pairs a (a+k) :=
  Sum.elim (firstFace w) (secondFace w)

theorem faces_inj (w : Range a k) : Function.Injective (faces w) := by
  have hd (z : Full k a) (u : Pairs k a) : firstFace w z ≠ secondFace w u := by
    intro he
    have hx := first_top w z
    rw [he] at hx
    change largest u.val.2.parts = a at hx
    exact w.lt.not_ge (hx ▸ u.property.second)
  rintro (z|z) (u|u) h
  · exact congrArg Sum.inl (first_inj w h)
  · exact False.elim (hd z u h)
  · exact False.elim (hd u z h.symm)
  exact congrArg Sum.inr (second_inj w h)

theorem erase_first (w : Range a k) (z : Pairs a (a+k)) (hx : largest z.val.1.parts = a) :
    ∃ v, firstFace w v = z := by
  have hp := top_eq z.val.1 w.a_pos hx
  have he := z.property.energy
  rw [hp, squares_singleton,Nat.cast_add] at he
  have hj := z.property.joint
  rw [hx, max_eq_right (Nat.le_add_right _ _)] at hj
  have hy : largest z.val.2.parts ≤ k := by omega
  have hv : largest z.val.2.parts = k := by
    by_contra hn
    have ht := cap_square z.val.2 (show largest z.val.2.parts ≤ k-1 by omega)
    rw [Nat.cast_add, Nat.cast_sub w.pos, Nat.cast_one] at ht
    have hq : (k:ℤ)^2 ≤ a := by exact_mod_cast w.square
    nlinarith only [he,ht,hq,show 0 ≤ (k:ℤ) by omega]
  have hm : k ∈ z.val.2.parts := (congrArg (fun j => j ∈ z.val.2.parts) hv).mp
    (largest_mem (by rw [z.val.2.parts_sum]; exact Nat.add_pos_right a w.pos))
  obtain ⟨q,hq⟩ := remove_part (Nat.add_comm a k) hm
  rw [hq,squares_cons] at he
  rw [hq,largest_cons] at hy
  have hat := w.twice
  have h : Admissible (onePart k w.pos) q := by
    constructor <;> try simp only [onePart,largest_singleton,squares_singleton]
    · nlinarith only [he]
    all_goals omega
  refine ⟨⟨⟨⟨_,_⟩,h⟩,rfl⟩,?_⟩
  exact Pairs.ext hp.symm hq.symm

theorem erase_second (w : Range a k) (z : Pairs a (a+k)) (hy : largest z.val.2.parts = a) :
    ∃ v, secondFace w v = z := by
  have hm : a ∈ z.val.2.parts := (congrArg (fun j => j ∈ z.val.2.parts) hy).mp
    (largest_mem (by rw [z.val.2.parts_sum]; exact Nat.add_pos_right a w.pos))
  obtain ⟨p,hp⟩ := remove_part (show a+k = a+k from rfl) hm
  have he := z.property.energy
  rw [hp,squares_cons,Nat.cast_add] at he
  have hj := z.property.joint
  rw [hy,max_eq_right (Nat.le_add_right _ _)] at hj
  have h₁ := top_le p
  have hat := w.twice
  have h : Admissible p z.val.1 := ⟨by nlinarith only [he],by omega,by omega,by omega⟩
  refine ⟨⟨⟨_,_⟩,h⟩,?_⟩
  exact Pairs.ext rfl hp.symm

theorem faces_iff (w : Range a k) (z : Pairs a (a+k)) :
    (∃ v, faces w v = z) ↔ largest z.val.1.parts = a ∨ largest z.val.2.parts = a := by
  constructor
  · rintro ⟨v|v,rfl⟩
    · exact Or.inl (first_top w v)
    exact Or.inr (second_top w v)
  rintro (h|h)
  · obtain ⟨v,hv⟩ := erase_first w z h
    exact ⟨Sum.inl v,hv⟩
  obtain ⟨v,hv⟩ := erase_second w z h
  exact ⟨Sum.inr v,hv⟩

end MirrorPeriods.Triangles
