module

public import MirrorPeriods.Triangles.Parts

/-!
# Removing a prescribed part with multiplicity
-/

@[expose] public section
namespace MirrorPeriods.Triangles

open Multiset

variable {a b c m n i : ℕ}

def onePart (a : ℕ) (ha : 0 < a) : a.Partition where
  parts := {a}
  parts_sum := sum_singleton _
  parts_pos := by
    simpa only [mem_singleton, forall_eq] using ha

def putPart {n : ℕ} (hi : 0 < i) (p : m.Partition) (hs : n = i + m) :
    n.Partition where
  parts := i ::ₘ p.parts
  parts_sum := by
    rw [sum_cons, p.parts_sum, hs]
  parts_pos := by
    intro j hj
    rcases mem_cons.mp hj with rfl|hj
    · exact hi
    · exact p.parts_pos hj

theorem remove_part {p : n.Partition} (hs : n = i + m) (hi : i ∈ p.parts) :
    ∃ q : m.Partition, p.parts = i ::ₘ q.parts := by
  obtain ⟨s,he⟩ := exists_cons_of_mem hi
  have h : Positive p.parts := fun _ hj => p.parts_pos hj
  rw [he] at h
  refine ⟨⟨s,fun {_} hj => h.tail _ hj,?_⟩,he⟩
  have h₁ := p.parts_sum
  rw [he, sum_cons] at h₁
  omega

theorem Pairs.ext {z w : Pairs a b}
    (h₁ : z.val.1.parts = w.val.1.parts) (h₂ : z.val.2.parts = w.val.2.parts) : z = w := by
  exact Subtype.ext (Prod.ext (Nat.Partition.ext h₁) (Nat.Partition.ext h₂))

theorem Pairs.project {z w : Pairs a b} (h : z = w) :
    z.val.1.parts = w.val.1.parts ∧ z.val.2.parts = w.val.2.parts := by
  exact ⟨congrArg (fun s : Pairs a b => s.val.1.parts) h,
    congrArg (fun s : Pairs a b => s.val.2.parts) h⟩

/-- Insert a part equal to the short side into the second partition. -/
def extend (ha : 0 < a) (hab : a ≤ b) (z : Pairs a b) : Pairs a (b+a) :=
  ⟨⟨z.val.1, putPart ha z.val.2 (Nat.add_comm b a)⟩, by
    have hx := top_le z.val.1
    have hy := z.property.second
    change Admissible z.val.1 (putPart ha z.val.2 (Nat.add_comm b a))
    constructor
    · simp only [putPart, squares_cons, Nat.cast_add]
      nlinarith only [z.property.energy]
    · omega
    all_goals simp only [putPart, largest_cons]
    all_goals omega⟩

theorem extend_injective (ha : 0 < a) (hab : a ≤ b) :
    Function.Injective (extend ha hab) := by
  intro z w h
  obtain ⟨hx,hy⟩ := Pairs.project h
  exact Pairs.ext hx ((cons_inj_right a).mp hy)

theorem must_have (ha : 0 < a) (hlarge : a*(a-1) ≤ b)
    (z : Pairs a (b+a)) : a ∈ z.val.2.parts := by
  by_contra hn
  have hs := z.property.second
  have hy : largest z.val.2.parts < a := by
    refine lt_of_le_of_ne hs ?_
    intro he
    apply hn
    refine (congrArg (fun j => j ∈ z.val.2.parts) he).mp ?_
    exact largest_mem (by rw [z.val.2.parts_sum]; omega)
  have he := z.property.energy
  have h₁ := cap_square z.val.1 (top_le _)
  have h₂ := cap_square z.val.2 (show largest z.val.2.parts ≤ a-1 by omega)
  have h₃ : (a:ℤ) * ↑(a-1) ≤ b := by exact_mod_cast hlarge
  rw [Nat.cast_sub ha,Nat.cast_one] at h₂ h₃
  rw [Nat.cast_add] at he h₂
  nlinarith only [h₁,h₂,he,h₃]

theorem extend_iff (ha : 0 < a) (hb : 2*a ≤ b) (z : Pairs a (b+a)) :
    (∃ w : Pairs a b, extend ha (by omega) w = z) ↔ a ∈ z.val.2.parts := by
  constructor
  · rintro ⟨w,rfl⟩
    exact mem_cons_self _ _
  intro hi
  obtain ⟨q,hq⟩ := remove_part (Nat.add_comm b a) hi
  have he := z.property.energy
  have hy := z.property.second
  rw [hq, largest_cons] at hy
  rw [hq, squares_cons, Nat.cast_add] at he
  have hx := top_le z.val.1
  have h : Admissible z.val.1 q := ⟨by nlinarith only [he],by omega,by omega,by omega⟩
  refine ⟨⟨⟨z.val.1,q⟩,h⟩,?_⟩
  exact Pairs.ext rfl hq.symm

theorem extend_bijective (ha : 0 < a) (hb : 2*a ≤ b) (hlarge : a*(a-1) ≤ b) :
    Function.Bijective (extend ha (show a ≤ b by omega)) := by
  exact ⟨extend_injective _ _, fun z => (extend_iff ha hb z).mpr (must_have ha hlarge z)⟩

def extendFull (ha : 0 < a) (hab : a ≤ b) (z : Full a b) : Full a (b+a) :=
  ⟨extend ha hab z.val,z.property⟩

theorem extendFull_bijective (ha : 0 < a) (hb : 2*a ≤ b) (hlarge : a*(a-1) ≤ b) :
    Function.Bijective (extendFull ha (show a ≤ b by omega)) := by
  obtain ⟨hi,hs⟩ := extend_bijective ha hb hlarge
  constructor
  · exact fun x y he => Subtype.ext (hi (congrArg Subtype.val he))
  intro z
  obtain ⟨w,hw⟩ := hs z.val
  have hp : w.val.1.parts = {a} := (Pairs.project hw).1.trans z.property
  exact ⟨⟨w,hp⟩,Subtype.ext hw⟩

theorem counts_step (ha : 0 < a) (hb : 2*a ≤ b) (hc : a*(a-1) ≤ b) :
    count a (b+a) = count a b ∧ fullCount a (b+a) = fullCount a b := by
  classical
  exact ⟨(Fintype.card_congr (Equiv.ofBijective _ (extend_bijective ha hb hc))).symm,
    (Fintype.card_congr (Equiv.ofBijective _ (extendFull_bijective ha hb hc))).symm⟩

/-- A step relation holds throughout each sufficiently large residue class. -/
theorem by_residue (f : ℕ → ℕ) {t : ℕ} (h : ∀ u ≥ t, f (u+a) = f u)
    (hb : t ≤ b) (hc : t ≤ c) (he : b%a = c%a) : f b = f c := by
  have hm (u i : ℕ) (hu : t ≤ u) : f (u+a*i) = f u := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.mul_succ, ← add_assoc, h _ (by omega), ih]
  have ht : b + a*(c/a) = c + a*(b/a) := by
    have hb' := Nat.mod_add_div b a
    have hc' := Nat.mod_add_div c a
    omega
  rw [← hm b (c/a) hb,ht,hm c (b/a) hc]

/-- Gräfnitz, Conjecture 1.46 (1), with an explicit threshold and no coprimality. -/
theorem fixed_side (ha : 0 < a) (hb : max (2*a) (a*(a-1)) ≤ b)
    (hc : max (2*a) (a*(a-1)) ≤ c) (he : b%a = c%a) :
    count a b = count a c := by
  exact by_residue (count a) (fun _ h => (counts_step ha (max_le_iff.mp h).1
    (max_le_iff.mp h).2).1) hb hc he

end MirrorPeriods.Triangles
