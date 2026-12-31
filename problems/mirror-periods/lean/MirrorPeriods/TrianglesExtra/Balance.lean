module

public import MirrorPeriods.TrianglesExtra.Fixed

/-!
# Balanced triangles and the two boundary correspondences for actual polynomials
-/

@[expose] public section
noncomputable section
open Multiset
namespace MirrorPeriods.Triangles.ZM

variable {n m u v : V} {f g h : LP} {a b k l x y : ℕ} {L R : Multiset ℕ} {c p : ℤ}
variable {A B D : Tags}

theorem halves_positive (ha : 2 ≤ a) : Positive (halves a) := by
  intro x hx
  simp [halves] at hx
  omega

theorem flip_halves (ha : 2 ≤ a) : flips (a+1) (halves (a+2)) = halves a := by
  have hh : largest (halves (a+2)) < a+1 := by rw [halves_largest]; omega
  rw [flips_map hh,halves,halves,map_cons,map_singleton]
  rw [show a+1-(a+2+1)/2 = a/2 by omega,show a+1-(a+2)/2 = (a+1)/2 by omega]
  exact cons_swap _ _ _

theorem balanced (ha : 2 ≤ a) : Realized a (a+1) (halves a) (halves (a+1)) := by
  induction a,ha using Nat.le_induction
  case base =>
    have h := (alpha (sides_one (a := 2) (by decide))
      (show (replicate 2 1).sum = 2 by decide) (sum_singleton 1) (by decide)).mpr (row_one (by decide))
    exact h
  case succ a ha ih =>
    have h := beta (adj_sides (a := a+1) (by omega)) (adj_sides (a := a) (by omega)).symm
      (halves_sum (a+1)) (halves_sum (a+2)) (halves_positive (by omega))
      (by rw [halves_largest]; omega) (by simp [halves]; omega)
    rw [flip_halves ha] at h
    exact h.mpr (ih.symm (adj_sides (by omega)))

theorem diagonal_sides (s : Sides k a) : Sides a (a+k) := by
  exact ⟨s.right,Nat.add_pos_left s.right _,Nat.coprime_self_add_right.mpr s.coprime.symm⟩

theorem first_occurs (w : Range a k) (s : Sides k a) (z : Full k a) :
    Occurs (firstFace w z) ↔ Occurs z.val := by
  change Realized a (a+k) {a} (k ::ₘ z.val.val.2.parts) ↔
    Realized k a z.val.val.1.parts z.val.val.2.parts
  rw [z.property]
  rw [vertical_single (diagonal_sides s) s.add (by rw [sum_cons,z.val.val.2.parts_sum,add_comm]) rfl]
  exact alpha s (sum_singleton _) z.val.val.2.parts_sum z.val.property.second

theorem second_occurs (w : Range a k) (s : Sides k a) (z : Pairs k a) :
    Occurs (secondFace w z) ↔ Occurs z := by
  change Realized a (a+k) z.val.2.parts (a ::ₘ z.val.1.parts) ↔
    Realized k a z.val.1.parts z.val.2.parts
  rw [add_comm a k,alpha s.symm z.val.2.parts_sum z.val.1.parts_sum z.property.first]
  exact swap_realized s.symm

abbrev ActualFaces (a k : ℕ) := ActualFull k a ⊕ Actual k a

def forget (v : ActualFaces a k) : Faces a k := v.map Subtype.val Subtype.val

theorem forget_inj : Function.Injective (forget (a := a) (k := k)) := by
  rintro (x|x) (y|y) h <;> simp [forget] at *
  · exact Subtype.ext h
  exact Subtype.ext h

theorem face_occurs (w : Range a k) (s : Sides k a) (v : ActualFaces a k) :
    Occurs (faces w (forget v)) := by
  rcases v with v|v
  · exact (first_occurs w s v.val).mpr v.property
  exact (second_occurs w s v.val).mpr v.property

def actualFaces (w : Range a k) (s : Sides k a) (v : ActualFaces a k) : Actual a (a+k) :=
  ⟨_,face_occurs w s v⟩

theorem actualFaces_inj (w : Range a k) (s : Sides k a) :
    Function.Injective (actualFaces w s) := by
  intro x y h
  exact forget_inj (faces_inj w (congrArg Subtype.val h))

theorem actualFaces_iff (w : Range a k) (s : Sides k a) (z : Actual a (a+k)) :
    (∃ v, actualFaces w s v = z) ↔
      largest z.val.val.1.parts = a ∨ largest z.val.val.2.parts = a := by
  rw [← faces_iff w]
  constructor
  · rintro ⟨v,rfl⟩; exact ⟨forget v,rfl⟩
  rintro ⟨v,he⟩
  have h : Occurs (faces w v) := he.symm ▸ z.property
  rcases v with v|v
  · exact ⟨.inl ⟨v,(first_occurs w s v).mp h⟩,Subtype.ext he⟩
  exact ⟨.inr ⟨v,(second_occurs w s v).mp h⟩,Subtype.ext he⟩

theorem actualFaces_bijective (s : Sides k a) (hk : 1 < k) (ha : (k+1)^2 < a) :
    Function.Bijective (actualFaces (in_range s.left ha.le) s) := by
  refine ⟨actualFaces_inj _ _,?_⟩
  intro z
  rw [actualFaces_iff,← faces_iff (in_range s.left ha.le)]
  exact (faces_bijective hk ha).2 z.val

def actualCentre (ha : 3 ≤ a) : Actual a (a+1) :=
  ⟨centre ha,balanced (by omega : 2 ≤ a)⟩

def actualSupplemented (w : Range a 1) (s : Sides 1 a) (ha : 3 ≤ a) :
    Option (ActualFaces a 1) → Actual a (a+1)
  | none => actualCentre ha
  | some v => actualFaces w s v

theorem actualSup_bijective (s : Sides 1 a) (ha : (1+1)^2 < a) :
    Function.Bijective (actualSupplemented (in_range s.left ha.le) s (by omega)) := by
  let w := in_range s.left ha.le
  constructor
  · rintro (_|x) (_|y) h
    · rfl
    · exact (misses_centre w (by omega) (forget y) (congrArg Subtype.val h.symm)).elim
    · exact (misses_centre w (by omega) (forget x) (congrArg Subtype.val h)).elim
    exact congrArg some (actualFaces_inj w s h)
  intro z
  rcases interior_or_image s.left ha z.val with hv|⟨_,hx,hy⟩
  · obtain ⟨v,he⟩ := (actualFaces_iff w s z).mpr ((faces_iff w z.val).mp hv)
    exact ⟨some v,he⟩
  exact ⟨none,Subtype.ext (Pairs.ext hx.symm hy.symm)⟩

theorem actual_diag (s : Sides k a) (ha : (k+1)^2 < a) :
    Z a (a+k) = Zstar k a + Z k a + if k = 1 then 1 else 0 := by
  classical
  have h := in_range s.left ha.le
  have hk := s.left
  rw [card_Z (diagonal_sides s) (by omega),card_Zstar s h.lt.ne,card_Z s h.lt.ne,
    Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  by_cases he : k = 1
  · subst k
    have hh := Fintype.card_congr (Equiv.ofBijective _ (actualSup_bijective s ha))
    rw [Fintype.card_option,Fintype.card_sum] at hh
    simpa using hh.symm
  have hh := Fintype.card_congr (Equiv.ofBijective _ (actualFaces_bijective s (by omega) ha))
  rw [Fintype.card_sum] at hh
  simpa [he] using hh.symm

theorem range_large (w : Range a k) : max (2*k) (k*(k-1)) ≤ a := by
  exact max_le w.twice ((Nat.mul_le_mul_left k (Nat.sub_le k 1)).trans (by rw [← sq]; exact w.square))

theorem actual_diagonal_step (s : Sides k a) (ha : (k+1)^2 < a) :
    Z (a+k) (a+k+k) = Z a (a+k) := by
  have h := range_large (in_range s.left ha.le)
  obtain ⟨hc,hf⟩ := actual_step s (by omega) (by omega)
  rw [actual_diag s.add (by omega),actual_diag s ha,hc,hf]

theorem actual_difference (s : Sides k a) (s' : Sides k b)
    (ha : (k+1)^2 < a) (hb : (k+1)^2 < b) (he : a%k = b%k) :
    Z a (a+k) = Z b (b+k) := by
  obtain ⟨hc,hf⟩ := actual_side s s' (range_large (in_range s.left ha.le))
    (range_large (in_range s'.left hb.le)) he
  rw [actual_diag s ha,actual_diag s' hb,hc,hf]

end MirrorPeriods.Triangles.ZM
