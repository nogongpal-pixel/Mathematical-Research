module

public import MirrorPeriods.TrianglesExtra.Statistic

/-!
# Primitive right triangles in fixed coordinates
-/

@[expose] public section
noncomputable section
open Multiset
namespace MirrorPeriods.Triangles.ZM

def hyp (a b : ℕ) : V := -((a : ℤ), (b : ℤ))

def base (b : ℕ) : V := (b,0)
def tip (a : ℕ) : V := (0,a)

structure Sides (a b : ℕ) : Prop where
  left : 0 < a
  right : 0 < b
  coprime : a.Coprime b

def InTriangle (a b : ℕ) (u : V) :=
  0 ≤ u.1 ∧ 0 ≤ u.2 ∧ (a:ℤ)*u.1 + b*u.2 ≤ (a:ℤ)*b

structure Triangle (a b : ℕ) (f : LP) : Prop where
  zero : 0 ∈ f.coeff.support
  hor : base b ∈ f.coeff.support
  ver : tip a ∈ f.coeff.support
  inside : ∀ u ∈ f.coeff.support, InTriangle a b u

variable {n m u v : V} {f g h : LP} {a b k l : ℕ} {L R : Multiset ℕ} {c p : ℤ}

theorem Sides.symm (s : Sides a b) : Sides b a := by
  exact ⟨s.right,s.left,s.coprime.symm⟩

theorem Sides.hyp (s : Sides a b) : Prim (ZM.hyp a b) := by
  apply Prim.neg
  refine ⟨(a.gcdA b,a.gcdB b),?_⟩
  change (a:ℤ)*a.gcdA b + b*a.gcdB b = 1
  rw [← Nat.gcd_eq_gcd_ab,s.coprime.gcd_eq_one,Nat.cast_one]

theorem Sides.apos (s : Sides a b) : (0:ℤ) < a := by
  exact_mod_cast s.left

theorem Sides.bpos (s : Sides a b) : (0:ℤ) < b := by
  exact_mod_cast s.right

theorem Sides.area (s : Sides a b) : (0:ℤ) < (a:ℤ)*b := by
  exact mul_pos s.apos s.bpos

@[simp] theorem height_hyp (a b : ℕ) (u : V) :
    height (hyp a b) u = -((a:ℤ)*u.1 + b*u.2) := by
  rw [hyp,neg_height]
  rfl

@[simp] theorem height_base (n : V) (b : ℕ) : height n (base b) = n.1 * b := by
  simp [height,base]

@[simp] theorem height_tip (n : V) (a : ℕ) : height n (tip a) = n.2 * a := by
  simp [height,tip]

theorem InTriangle.x (h : InTriangle a b u) (s : Sides a b) : u.1 ≤ (b:ℤ) := by
  apply le_of_mul_le_mul_left _ s.apos
  exact (le_add_of_nonneg_right (mul_nonneg s.bpos.le h.2.1)).trans h.2.2

theorem InTriangle.y (h : InTriangle a b u) (s : Sides a b) : u.2 ≤ (a:ℤ) := by
  apply le_of_mul_le_mul_left _ s.bpos
  rw [mul_comm (b:ℤ) (a:ℤ)]
  exact (le_add_of_nonneg_left (mul_nonneg s.apos.le h.1)).trans h.2.2

theorem InTriangle.low (h : InTriangle a b u) (s : Sides a b) {z : ℤ}
    (h₀ : z ≤ 0) (h₁ : z ≤ height n (base b)) (h₂ : z ≤ height n (tip a)) :
    z ≤ height n u := by
  rw [height_base] at h₁
  rw [height_tip] at h₂
  apply le_of_mul_le_mul_left _ s.area
  unfold height
  linarith only [mul_le_mul_of_nonneg_right h₁ (mul_nonneg s.apos.le h.1),
    mul_le_mul_of_nonneg_right h₂ (mul_nonneg s.bpos.le h.2.1),
    mul_le_mul_of_nonpos_left h.2.2 h₀]

theorem Triangle.ne (h : Triangle a b f) : f ≠ 0 := by
  intro he
  have hh := h.zero
  simp [he] at hh

theorem Triangle.mem (h : Triangle a b f) (s : Sides a b) (hu : InTriangle a b u) :
    Inside f u := by
  intro n _
  exact hu.low s (by simpa using H_le n h.zero) (H_le n h.hor) (H_le n h.ver)

theorem Triangle.height_eq (h : Triangle a b f) (s : Sides a b) (n : V) :
    H n f = min 0 (min (height n (base b)) (height n (tip a))) := by
  refine le_antisymm (le_min (by simpa using H_le n h.zero) (le_min (H_le n h.hor) (H_le n h.ver))) ?_
  obtain ⟨u,hu,he⟩ := H_mem n h.ne
  rw [← he]
  exact (h.inside _ hu).low s (min_le_left _ _)
    ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))

theorem Triangle.Hx (h : Triangle a b f) (s : Sides a b) : H ex f = 0 := by
  rw [h.height_eq s]
  simp [height,base,tip,ex]

theorem Triangle.Hy (h : Triangle a b f) (s : Sides a b) : H ey f = 0 := by
  rw [h.height_eq s]
  simp [height,base,tip,ey]

theorem Triangle.Hd (h : Triangle a b f) (s : Sides a b) :
    H (hyp a b) f = -((a:ℤ)*b) := by
  rw [h.height_eq s,height_hyp,height_hyp]
  simp only [base,tip,mul_zero,add_zero,zero_add,mul_comm (b:ℤ) (a:ℤ),min_self]
  exact min_eq_right (neg_nonpos.mpr s.area.le)

theorem Triangle.Wx (h : Triangle a b f) (s : Sides a b) : width ex f = b := by
  rw [width,h.Hx s,h.height_eq s,neg_height,neg_height,ex_height,ex_height]
  simp [base,tip]

theorem Triangle.Wy (h : Triangle a b f) (s : Sides a b) : width ey f = a := by
  rw [width,h.Hy s,h.height_eq s,neg_height,neg_height,ey_height,ey_height]
  simp [base,tip]

theorem Triangle.inside_iff (h : Triangle a b f) (s : Sides a b) :
    Inside f u ↔ InTriangle a b u := by
  refine ⟨?_,h.mem s⟩
  intro hu
  have hx := hu _ prim_ex
  have hy := hu _ prim_ey
  have hz := hu _ s.hyp
  rw [h.Hx s,ex_height] at hx
  rw [h.Hy s,ey_height] at hy
  rw [h.Hd s,height_hyp] at hz
  exact ⟨hx,hy,neg_le_neg_iff.mp hz⟩

theorem Triangle.not_unit (h : Triangle a b f) (s : Sides a b) : ¬IsUnit f := by
  intro hu
  exact s.bpos.ne ((width_unit ex hu).symm.trans (h.Wx s))

end MirrorPeriods.Triangles.ZM
