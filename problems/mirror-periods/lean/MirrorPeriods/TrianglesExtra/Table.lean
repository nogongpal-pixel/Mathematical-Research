module

public import MirrorPeriods.TrianglesExtra.Sketch

/-!
# Existence of the six positive residue representatives
-/

@[expose] public section
noncomputable section
open Multiset
namespace MirrorPeriods.Triangles.ZM

open Kind

def Kind.left (s : Kind) (a : ℕ) : Multiset ℕ :=
  match s with
  | A => replicate a 1
  | B => halves a
  | C => (a-1) ::ₘ {1}
  | D | E | F => {a}

def Kind.right (s : Kind) (a : ℕ) : Multiset ℕ :=
  match s with
  | A => {1}
  | B => halves (a+1)
  | C => replicate (a-1) (a-1)
  | D => replicate (a+1) 1
  | E => 1 ::ₘ replicate a (a-1)
  | F => four ((a+1)/2) (a%2)

def Kind.plus (s : Kind) (a : ℕ) : ℕ :=
  match s with
  | A => 1
  | B | D => a+1
  | C => (a-1)^2
  | E => a*(a-1)+1
  | F => 2*a+1

def Kind.minus (s : Kind) (a : ℕ) : ℕ :=
  match s with
  | A | B | C => a-1
  | D => a^2-1
  | E | F => 2*a-1

variable {T : ℕ → ℤ} {a b c i j k l r x y w : ℕ} {L R : Multiset ℕ}
variable {s t : Kind}
theorem residue_sides (ha : 0 < a) (hb : b = w*a+1) : Sides a b := by
  refine ⟨ha,by omega,?_⟩
  rw [hb,Nat.coprime_mul_right_add_right]
  exact Nat.coprime_one_right _

theorem Kind.eq_grade (s : Kind) (ha : 4 ≤ a) : s.plus a = s.grade a*a+1 := by
  obtain ⟨d,rfl⟩ : ∃ d, a = d+4 := ⟨a-4,by omega⟩
  cases s <;> simp [plus,grade,show d+4-1=d+3 by omega,show d+4-2=d+2 by omega] <;> ring

theorem Kind.plus_sides (s : Kind) (ha : 4 ≤ a) : Sides a (s.plus a) := by
  exact residue_sides (by omega) (s.eq_grade ha)

theorem Kind.population (s : Kind) (ha : 4 ≤ a) : (s.right a).card = s.initial a + s.grade a := by
  cases s <;> simp [right,initial,grade,halves,four,triple] <;> omega

theorem max_copies (x k : ℕ) : largest (replicate k x) ≤ x := by
  exact largest_le.mpr fun _ h => (mem_replicate.mp h).2.le

theorem ones_pos (a : ℕ) : Positive (replicate a 1) := by
  intro i hi
  rw [(mem_replicate.mp hi).2]
  decide

theorem Kind.strict (s : Kind) (ha : 4 ≤ a) : largest (s.right a) < a := by
  cases s <;> simp only [right,largest_singleton,halves_largest,four,largest_cons,triple_top] <;>
    first | omega | exact lt_of_le_of_lt (max_copies ..) (by omega) | rw [max_lt_iff]; exact ⟨by omega,lt_of_le_of_lt (max_copies ..) (by omega)⟩

theorem familyC (ha : 4 ≤ a) :
    Realized a ((a-1)^2) ((a-1) ::ₘ {1}) (replicate (a-1) (a-1)) := by
  have ht := C.plus_sides ha
  change Sides a ((a-1)^2) at ht
  obtain ⟨d,rfl⟩ : ∃ d, a = d+1 := ⟨a-1,by omega⟩
  simp only [Nat.add_sub_cancel] at ht ⊢
  have hd : 0 < d := by omega
  have hh := (alpha (sides_one hd) (L:=replicate d 1) (by simp) (sum_singleton 1) (by rw [largest_singleton]; omega)).mpr (row_one hd)
  rw [add_comm 1 d] at hh
  have hw : largest (replicate d 1) < d+1 := lt_of_le_of_lt (max_copies ..) (by omega)
  have hx := (beta (adj_sides hd).symm ht (L:=d ::ₘ {1}) (by simp) (R:=replicate d 1)
    (by simp) (ones_pos _) hw.le (by rw [card_replicate]; ring)).mp (hh.symm (adj_sides hd))
  rwa [flips_map hw,map_replicate,Nat.add_sub_cancel] at hx

theorem familyE (ha : 4 ≤ a) :
    Realized a (a*(a-1)+1) {a} (1 ::ₘ replicate a (a-1)) := by
  have ht := E.plus_sides ha
  change Sides a (a*(a-1)+1) at ht
  obtain ⟨d,rfl⟩ : ∃ d, a = d+1 := ⟨a-1,by omega⟩
  simp only [Nat.add_sub_cancel] at ht ⊢
  have hd : 0 < d := by omega
  have hs := adj_sides hd
  have hh := (alpha hs (sum_singleton d) (R:=replicate (d+1) 1) (by simp [add_comm])
    ((max_copies ..).trans hd)).mpr (familyD hd)
  have hw : largest (d ::ₘ replicate (d+1) 1) < d+1 := by
    rw [largest_cons,max_lt_iff]
    exact ⟨by omega,lt_of_le_of_lt (max_copies ..) (by omega)⟩
  have hv : Positive (d ::ₘ replicate (d+1) 1) := by
    intro i hi
    rcases mem_cons.mp hi with rfl|hi
    · omega
    exact ones_pos _ _ hi
  have he : (d ::ₘ replicate (d+1) 1).sum = d+1+d := by simp [add_comm]
  have hs' := hs.symm.add
  rw [add_comm d (d+1)] at hs'
  have hx := (vertical_single hs' hs.add he rfl).mpr hh
  have hb := (beta hs' ht (sum_singleton _) he hv hw.le
    (by rw [card_cons,card_replicate]; ring)).mp hx
  rwa [flips_map hw,map_cons,map_replicate,Nat.add_sub_cancel,Nat.add_sub_cancel_left] at hb

theorem Kind.realized (s : Kind) (ha : 4 ≤ a) : Realized a (s.plus a) (s.left a) (s.right a) := by
  cases s
  · exact row_one (by omega)
  · exact balanced (by omega)
  · exact familyC ha
  · exact familyD (by omega)
  · exact familyE ha
  exact familyF (t:=(a+1)/2) (e:=a%2) (by omega) (by omega) (by omega)

theorem Kind.stair (s : Kind) (ha : 4 ≤ a) :
    Stair a (s.plus a) (s.grade a) (s.left a) (s.right a) := by
  exact (s.realized ha).stair (s.plus_sides ha) (s.eq_grade ha)

theorem Kind.profile (s : Kind) (ha : 4 ≤ a) :
    ∀ i ≤ a, roof (s.plus a) (s.grade a) (s.right a) i = s.sketch a i := by
  exact (s.stair ha).by_card ha (s.strict ha) (s.population ha) rfl

theorem Kind.right_inj (ha : 4 ≤ a) (he : s.right a = t.right a) : s = t := by
  have hs := (s.stair ha).right
  rw [he,(t.stair ha).right,s.eq_grade ha,t.eq_grade ha] at hs
  have hg : s.grade a = t.grade a := (mul_right_cancel₀ (by omega : a ≠ 0) (Nat.add_right_cancel hs)).symm
  have hh := s.population ha
  rw [he,t.population ha,hg] at hh
  exact identify ha (Nat.add_right_cancel hh.symm) hg

theorem Stair.six (h : Stair a b w L R) (ha : 4 ≤ a) (hc : largest R < a) :
    ∃ s : Kind, w = s.grade a ∧ b = s.plus a ∧ L = s.left a ∧ R = s.right a := by
  obtain ⟨s,hs⟩ := h.classify ha
  exact ⟨s,h.core_unique (s.stair ha) hc (s.strict ha) fun i hi =>
    (hs i hi).trans (s.profile ha i hi).symm⟩

end MirrorPeriods.Triangles.ZM
