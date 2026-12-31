module

public import MirrorPeriods.Index.Scales

/-!
# A factor separating any two monomials of the auxiliary relation
-/

@[expose] public section
namespace MirrorPeriods.Index

variable {l : ℕ} {p d s r : ℤ}

structure Gap (l : ℕ) (p d s r : ℤ) : Prop where
  r4 : 4 ≤ r
  d1 : 1 ≤ d
  down : r*d ≤ p
  up : p ≤ r^3*d
  s1 : r^(3*width l+1) ≤ s
  top : s^l ≤ p

def core (p s : ℤ) (i : Box l) := p^(i.1.val + i.2.1.val) * s^i.2.2.val

namespace Gap

variable (h : Gap l p d s r)

include h

theorem r1 : 1 ≤ r := by
  exact le_trans (by decide) h.r4

theorem sb : 1 ≤ s := (one_le_pow₀ h.r1).trans h.s1

theorem pb : 1 ≤ p := (one_le_pow₀ h.sb).trans h.top

theorem mon_pos (i : Box l) : 0 < mon p d s i :=
  mul_pos (mul_pos (pow_pos h.pb _) (pow_pos h.d1 _)) (pow_pos h.sb _)

theorem smaller (i : Box l) : mon p d s i ≤ core p s i := by
  have hd : d ≤ p := (le_mul_of_one_le_left (show 0 < d from h.d1).le h.r1).trans h.down
  rw [mon, core, pow_add]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (show 0 < d from h.d1).le hd _) (pow_pos h.pb _).le)
    (pow_pos h.sb _).le

theorem larger (i : Box l) : core p s i ≤ r^(3*width l)*mon p d s i := by
  have h1 := pow_le_pow_left₀ (show 0 < p from h.pb).le h.up i.2.1.val
  rw [mul_pow, ← pow_mul] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ h.r1 (Nat.mul_le_mul_left 3 i.2.1.isLt.le)) (pow_pos h.d1 _).le)
  rw [core, pow_add, mon]
  simpa only [mul_assoc, mul_left_comm (r^_) (p^_)] using
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (pow_pos h.pb i.1.val).le)
      (pow_pos h.sb i.2.2.val).le

theorem compare_core {i j : Box l} (hc : s*core p s i ≤ core p s j) :
    r*mon p d s i ≤ mon p d s j := by
  apply Int.le_of_mul_le_mul_left _ (pow_pos (show 0 < r from h.r1) (3*width l))
  rw [← mul_assoc, ← pow_succ]
  exact (mul_le_mul h.s1 (h.smaller i) (h.mon_pos _).le
    (show 0 < s from h.sb).le).trans (hc.trans (h.larger j))

theorem first {i j : Box l} (h₁ : i.1.val+i.2.1.val < j.1.val+j.2.1.val) :
    r*mon p d s i ≤ mon p d s j := by
  apply h.compare_core
  rw [core, core, mul_left_comm, ← pow_succ']
  refine (mul_le_mul_of_nonneg_left
    ((pow_le_pow_right₀ h.sb i.2.2.isLt).trans h.top) (pow_pos h.pb _).le).trans ?_
  rw [← pow_succ]
  exact (pow_le_pow_right₀ h.pb h₁).trans
    (le_mul_of_one_le_right (pow_pos h.pb _).le (one_le_pow₀ h.sb))

theorem third {i j : Box l} (h₁ : i.1.val+i.2.1.val = j.1.val+j.2.1.val)
    (h₂ : i.2.2.val < j.2.2.val) : r*mon p d s i ≤ mon p d s j := by
  apply h.compare_core
  rw [core, core, h₁, mul_left_comm, ← pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.sb h₂) (pow_pos h.pb _).le

theorem second {i j : Box l} (h₁ : i.1.val+i.2.1.val = j.1.val+j.2.1.val)
    (h₂ : i.2.2.val = j.2.2.val) (h₃ : j.2.1.val < i.2.1.val) :
    r*mon p d s i ≤ mon p d s j := by
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le h₃
  have hb : j.1.val = i.1.val+(a+1) := by omega
  have he : r * d^(a+1) ≤ p^(a+1) :=
    (mul_le_mul_of_nonneg_right (le_self_pow₀ h.r1 (Nat.succ_ne_zero a))
      (pow_pos h.d1 _).le).trans (by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (mul_pos h.r1 h.d1).le h.down _)
  rw [mon, mon, h₂, hb, show i.2.1.val = j.2.1.val + (a+1) by omega,
    pow_add d j.2.1.val, pow_add p i.1.val]
  simpa only [mul_assoc, mul_left_comm, mul_comm] using mul_le_mul_of_nonneg_right he
    (mul_pos (mul_pos (pow_pos h.pb i.1.val) (pow_pos h.d1 j.2.1.val))
      (pow_pos h.sb j.2.2.val)).le

theorem separate {i j : Box l} (hne : i ≠ j) :
    r*mon p d s i ≤ mon p d s j ∨ r*mon p d s j ≤ mon p d s i := by
  rcases lt_trichotomy (i.1.val+i.2.1.val) (j.1.val+j.2.1.val) with h₁|h₁|h₁
  · exact .inl (h.first h₁)
  swap
  · exact .inr (h.first h₁)
  rcases lt_trichotomy i.2.2.val j.2.2.val with h₂|h₂|h₂
  · exact .inl (h.third h₁ h₂)
  swap
  · exact .inr (h.third h₁.symm h₂)
  rcases lt_trichotomy j.2.1.val i.2.1.val with h₃|h₃|h₃
  · exact .inl (h.second h₁ h₂ h₃)
  swap
  · exact .inr (h.second h₁.symm h₂.symm h₃)
  exact absurd (Prod.ext (Fin.ext (by omega))
    (Prod.ext (Fin.ext h₃.symm) (Fin.ext h₂))) hne

theorem bound (i : Box l) : mon p d s i ≤ p^(2*width l+1) := by
  refine (h.smaller i).trans ?_
  rw [core, pow_succ]
  exact mul_le_mul (pow_le_pow_right₀ h.pb (by omega))
    ((pow_le_pow_right₀ h.sb i.2.2.isLt.le).trans h.top) (pow_pos h.sb _).le
    (pow_pos h.pb _).le

end Gap

end MirrorPeriods.Index
