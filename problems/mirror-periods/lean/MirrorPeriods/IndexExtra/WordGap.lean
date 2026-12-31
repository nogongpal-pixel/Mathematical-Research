module

public import MirrorPeriods.IndexExtra.Family
public import MirrorPeriods.Index.Winner

/-!
# Dominance for monomials indexed by binary words
-/

@[expose] public section
namespace MirrorPeriods.Index

open Finset

variable {p d s r z : ℤ} {k : ℕ} {f : Word k → ℤ}

structure WordGap (k : ℕ) (p d s r : ℤ) (f : Word k → ℤ) : Prop where
  r4 : 4 ≤ r
  d1 : 1 ≤ d
  down : r*d ≤ p
  up : p ≤ r^3*d
  s1 : r^(3*spanA k+1) ≤ s
  f1 : ∀ u, 1 ≤ f u
  top : ∀ u, s * f u ≤ p
  ordered : ∀ {u v}, u ≠ v → s * f u ≤ f v ∨ s * f v ≤ f u

namespace WordGap

def stripped (p : ℤ) (f : Word k → ℤ) (i : Family k) :=
  p^(i.1.val + i.2.1.val) * f i.2.2

variable (h : WordGap k p d s r f)

include h

theorem r1 : 1 ≤ r := le_trans (by decide) h.r4

theorem sb : 1 ≤ s := (one_le_pow₀ h.r1).trans h.s1

theorem pb : 1 ≤ p := (one_le_mul_of_one_le_of_one_le h.r1 h.d1).trans h.down

theorem positive (i : Family k) : 0 < value p d f i :=
  mul_pos (mul_pos (pow_pos h.pb _) (pow_pos h.d1 _)) (h.f1 _)

theorem smaller (i : Family k) : value p d f i ≤ stripped p f i := by
  have hd : d ≤ p := (le_mul_of_one_le_left (show 0 < d from h.d1).le h.r1).trans h.down
  rw [value, stripped, pow_add]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (show 0 < d from h.d1).le hd _) (pow_pos h.pb _).le)
    (show 0 < f i.2.2 from h.f1 _).le

theorem larger (i : Family k) : stripped p f i ≤ r^(3*spanA k)*value p d f i := by
  have h1 := pow_le_pow_left₀ (show 0 < p from h.pb).le h.up i.2.1.val
  rw [mul_pow, ← pow_mul] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ h.r1 (Nat.mul_le_mul_left 3 i.2.1.isLt.le)) (pow_pos h.d1 _).le)
  rw [stripped, pow_add, value]
  simpa only [mul_assoc, mul_left_comm (r^_) (p^_)] using
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (pow_pos h.pb i.1.val).le)
      (show 0 < f i.2.2 from h.f1 _).le

theorem compare {i j : Family k} (hc : s*stripped p f i ≤ stripped p f j) :
    r*value p d f i ≤ value p d f j := by
  apply Int.le_of_mul_le_mul_left _ (pow_pos (show 0 < r from h.r1) (3*spanA k))
  rw [← mul_assoc, ← pow_succ]
  exact (mul_le_mul h.s1 (h.smaller i) (h.positive _).le
    (show 0 < s from h.sb).le).trans (hc.trans (h.larger j))

theorem first {i j : Family k} (h₁ : i.1.val+i.2.1.val < j.1.val+j.2.1.val) :
    r*value p d f i ≤ value p d f j := by
  apply h.compare
  rw [stripped, stripped, mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (h.top i.2.2) (pow_pos h.pb _).le).trans ?_
  rw [← pow_succ]
  exact (pow_le_pow_right₀ h.pb h₁).trans
    (le_mul_of_one_le_right (pow_pos h.pb _).le (h.f1 _))

theorem third {i j : Family k} (h₁ : i.1.val+i.2.1.val = j.1.val+j.2.1.val)
    (h₂ : s*f i.2.2 ≤ f j.2.2) : r*value p d f i ≤ value p d f j := by
  apply h.compare
  rw [stripped, stripped, h₁, mul_left_comm]
  exact mul_le_mul_of_nonneg_left h₂ (pow_pos h.pb _).le

theorem second {i j : Family k} (h₁ : i.1.val+i.2.1.val = j.1.val+j.2.1.val)
    (h₂ : i.2.2 = j.2.2) (h₃ : j.2.1.val < i.2.1.val) :
    r*value p d f i ≤ value p d f j := by
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le h₃
  have hb : j.1.val = i.1.val+(a+1) := by omega
  have he : r * d^(a+1) ≤ p^(a+1) := by
    apply (mul_le_mul_of_nonneg_right (le_self_pow₀ h.r1 (Nat.succ_ne_zero a))
      (pow_pos h.d1 _).le).trans
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_pos h.r1 h.d1).le h.down _
  rw [value, value, h₂, hb, show i.2.1.val = j.2.1.val + (a+1) by omega,
    pow_add d j.2.1.val, pow_add p i.1.val]
  simpa only [mul_assoc, mul_left_comm, mul_comm] using mul_le_mul_of_nonneg_right he
    (mul_pos (mul_pos (pow_pos h.pb i.1.val) (pow_pos h.d1 j.2.1.val))
      (show 0 < f j.2.2 from h.f1 _)).le

theorem separate {i j : Family k} (hne : i ≠ j) :
    r*value p d f i ≤ value p d f j ∨ r*value p d f j ≤ value p d f i := by
  rcases lt_trichotomy (i.1.val+i.2.1.val) (j.1.val+j.2.1.val) with h₁|h₁|h₁
  · exact .inl (h.first h₁)
  swap
  · exact .inr (h.first h₁)
  by_cases h₂ : i.2.2 = j.2.2
  swap
  · exact (h.ordered h₂).imp (h.third h₁) (h.third h₁.symm)
  rcases lt_trichotomy j.2.1.val i.2.1.val with h₃|h₃|h₃
  · exact .inl (h.second h₁ h₂ h₃)
  swap
  · exact .inr (h.second h₁.symm h₂.symm h₃)
  exact absurd (Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext h₃.symm) h₂)) hne

theorem bound (i : Family k) : r*value p d f i ≤ p^(2*spanA k) := by
  have hrs : r ≤ s := (le_self_pow₀ h.r1 (Nat.succ_ne_zero _)).trans h.s1
  apply (mul_le_mul hrs (h.smaller i) (h.positive _).le (show 0 < s from h.sb).le).trans
  rw [stripped, mul_left_comm]
  apply (mul_le_mul_of_nonneg_left (h.top i.2.2) (pow_pos h.pb _).le).trans
  rw [← pow_succ]
  exact pow_le_pow_right₀ h.pb (by omega)

theorem integer {a : Family k → ℤ}
    (ha : ∃ i, a i ≠ 0) (hz : ∑ i, |a i| < r) (hd : z ∣ ∑ i, a i * value p d f i) :
    z ≤ p^(2*spanA k) := by
  have hr := h.r4
  have hn := winner ha h.positive (show 1 < r by omega) hz h.separate
  refine (Int.le_of_dvd (abs_pos.mpr hn) ((dvd_abs _ _).mpr hd)).trans ?_
  have hu := sum_scaled (a := a) univ (show 0 ≤ r by omega)
    (pow_pos h.pb (2*spanA k)).le h.positive (fun i _ _ => h.bound i)
  apply Int.le_of_mul_le_mul_left _ (show 0 < r by omega)
  exact hu.trans (mul_le_mul_of_nonneg_right hz.le (pow_pos h.pb _).le)

end WordGap

end MirrorPeriods.Index
