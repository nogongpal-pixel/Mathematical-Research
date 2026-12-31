module

public import MirrorPeriods.TrianglesExtra.Table

/-!
# Horizontal complement exchanges the two residue classes
-/

@[expose] public section
noncomputable section
open Multiset
namespace MirrorPeriods.Triangles.ZM

open Kind

inductive Residue
  | pos | neg
  deriving DecidableEq

def Residue.value (r : Residue) (a : ℕ) : ℕ := match r with
  | .pos => 1
  | .neg => a-1

def Kind.baseLength (s : Kind) (r : Residue) (a : ℕ) :=
  match r with
  | .pos => s.plus a
  | .neg => s.minus a

def Kind.partsY (s : Kind) (r : Residue) (a : ℕ) :=
  match r with
  | .pos => s.right a
  | .neg => flips a (s.right a)

structure Core (a b : ℕ) (L R : Multiset ℕ) : Prop where
  sides : Sides a b
  poly : Realized a b L R
  strict : largest R < a

variable {δ : Residue}

variable {T : ℕ → ℤ} {a b c i j k l r x y w : ℕ} {L R : Multiset ℕ}
variable {s t : Kind}
theorem coprime_mod (a b : ℕ) : a.Coprime (b%a) ↔ a.Coprime b := by
  rw [Nat.coprime_iff_gcd_eq_one,Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec a b,Nat.gcd_comm]

theorem Sides.nonzero (h : Sides a b) (ha : 1 < a) : 0 < b%a := by
  have hv := (coprime_mod a b).mpr h.coprime
  by_contra! hh
  rw [show b%a = 0 by omega] at hv
  simp at hv
  omega

theorem Sides.mate (h : Sides a b) (ha : 1 < a) (he : b+k = a*j) :
    b%a + k%a = a ∧ Sides a k := by
  have hp := h.nonzero ha
  have hb := Nat.mod_lt b h.left
  have hk := Nat.mod_lt k h.left
  have hm : (b%a + k%a)%a = 0 := by rw [← Nat.add_mod,he,Nat.mul_mod_right]
  have hx : a ≤ b%a + k%a := by
    by_contra! hn
    rw [Nat.mod_eq_of_lt hn] at hm
    omega
  rw [Nat.mod_eq_sub_mod hx,Nat.mod_eq_of_lt (show b%a + k%a - a < a by omega)] at hm
  refine ⟨by omega, h.left, lt_of_lt_of_le (show 0 < k%a by omega) (Nat.mod_le _ _),?_⟩
  rw [← coprime_mod,show k%a = a - b%a by omega,Nat.coprime_self_sub_right hb.le,coprime_mod]
  exact h.coprime

theorem Residue.sides (ha : 4 ≤ a) (he : b%a = δ.value a) : Sides a b := by
  have hh : 0 < δ.value a := by cases δ <;> simp [value]; omega
  refine ⟨by omega,lt_of_lt_of_le (show 0 < b%a by omega) (Nat.mod_le _ _),?_⟩
  rw [← coprime_mod,he]
  cases δ
  · exact Nat.coprime_one_right _
  rw [value,Nat.coprime_self_sub_right (by omega)]
  exact Nat.coprime_one_right _

theorem Realized.facts (h : Realized a b L R) (u : Sides a b) :
    L.sum = a ∧ R.sum = b ∧ Positive L ∧ Positive R ∧ largest R ≤ a := by
  obtain ⟨f,hf⟩ := h.data u
  refine ⟨hf.left,hf.right,hf.lp,hf.rp,?_⟩
  have hh := hf.path.largest_le prim_ey (by rw [hf.Wy]; exact u.apos)
  rw [hf.Wy,hf.horizontal] at hh
  omega

theorem Core.flip (h : Core a b L R) (ha : 1 < a) :
    b%a + (flips a R).sum%a = a ∧ Core a (flips a R).sum L (flips a R) := by
  obtain ⟨hl,hr,_,hp,_⟩ := h.poly.facts h.sides
  have he : b+(flips a R).sum = a*R.card := by rw [add_comm,← hr,flips_sum h.strict.le]
  obtain ⟨hb,hs⟩ := h.sides.mate ha he
  exact ⟨hb,hs,(beta h.sides hs hl hr hp h.strict.le he).mp h.poly, flips_lt h.sides.left hp⟩

theorem Core.positive (h : Core a b L R) (ha : 4 ≤ a) (he : b%a = 1) :
    ∃ s : Kind, L = s.left a ∧ R = s.right a := by
  have hh : b = b/a*a+1 := by rw [add_comm,mul_comm,← he,Nat.mod_add_div]
  obtain ⟨s,_,_,hl,hr⟩ := (h.poly.stair h.sides hh).six ha h.strict
  exact ⟨s,hl,hr⟩

theorem Core.six (h : Core a b L R) (ha : 4 ≤ a) (he : b%a = δ.value a) :
    ∃ s : Kind, L = s.left a ∧ R = s.partsY δ a := by
  cases δ
  · exact h.positive ha he
  rw [Residue.value] at he
  obtain ⟨hx,ht⟩ := h.flip (by omega)
  obtain ⟨s,hl,hr⟩ := ht.positive ha (by omega)
  have hp := (h.poly.facts h.sides).2.2.2.1
  exact ⟨s,hl,by rw [Kind.partsY,← hr,flips_flip hp h.strict]⟩

theorem Kind.complement (s : Kind) (ha : 4 ≤ a) : s.minus a + s.plus a = a*(s.right a).card := by
  rw [s.population ha]
  cases s <;> simp only [minus,plus,initial,grade]
  all_goals obtain ⟨d,rfl⟩ : ∃ d, a = d+4 := ⟨a-4,by omega⟩
  all_goals simp only [show d+4-1=d+3 by omega,show d+4-2=d+2 by omega,
    show 2*(d+4)-1=2*d+7 by omega,show (d+4)^2-1=d*d+8*d+15 by
      rw [show (d+4)^2=d*d+8*d+15+1 by ring,Nat.add_sub_cancel]]
  all_goals ring

theorem Kind.minus_sum (s : Kind) (ha : 4 ≤ a) : (flips a (s.right a)).sum = s.minus a := by
  have hx := flips_sum (s.strict ha).le
  rw [(s.stair ha).right,← s.complement ha] at hx
  exact Nat.add_right_cancel hx

theorem Kind.core (s : Kind) (δ : Residue) (ha : 4 ≤ a) :
    (s.baseLength δ a)%a = δ.value a ∧ Core a (s.baseLength δ a) (s.left a) (s.partsY δ a) := by
  have hp : Core a (s.plus a) (s.left a) (s.right a) := ⟨s.plus_sides ha,s.realized ha,s.strict ha⟩
  have hs : s.plus a % a = 1 := by
    rw [s.eq_grade ha,add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
  cases δ
  · exact ⟨hs,hp⟩
  obtain ⟨he,hh⟩ := hp.flip (by omega)
  rw [s.minus_sum ha] at he hh
  exact ⟨by rw [Residue.value,baseLength]; omega,hh⟩

theorem Kind.partsY_inj (ha : 4 ≤ a) (he : s.partsY δ a = t.partsY δ a) : s = t := by
  apply right_inj ha
  cases δ
  · exact he
  simp only [partsY] at he
  rw [← flips_flip (s.stair ha).rp (s.strict ha),he,flips_flip (t.stair ha).rp (t.strict ha)]

end MirrorPeriods.Triangles.ZM
