module

public import MirrorPeriods.Index.Relation
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# An auxiliary polynomial relation with three bounded exponents
-/

@[expose] public section
namespace MirrorPeriods.Index

open Polynomial

def width (l : ℕ) := 8*l^2

abbrev Box (l : ℕ) := Fin (width l) × Fin (width l) × Fin l

def mon {l : ℕ} (p d s : ℤ) (i : Box l) : ℤ :=
  p^i.1.val * d^i.2.1.val * s^i.2.2.val

noncomputable def aux {l : ℕ} (p d s q r : ℤ[X]) (i : Box l) : ℤ[X] :=
  p^i.1.val * q^(width l-i.1.val) *
  (d^i.2.1.val * q^(width l-i.2.1.val)) *
  (s^i.2.2.val * r^(l-i.2.2.val))

theorem box_card (l : ℕ) (hl : 0 < l) : 34*l^5+1 < Fintype.card (Box l) := by
  unfold Box
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, width]
  linarith only [show 1 ≤ l^5 from Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hl.ne')]

variable {l b m : ℕ} {p d s q r : ℤ[X]}

theorem degree_fill (hp : p.natDegree ≤ b) (hq : q.natDegree ≤ b)
    {i : ℕ} (hi : i ≤ m) : (p^i * q^(m-i)).natDegree ≤ m*b := by
  refine (natDegree_mul_le_of_le (natDegree_pow_le_of_le i hp)
    (natDegree_pow_le_of_le (m-i) hq)).trans ?_
  rw [← add_mul, Nat.add_sub_of_le hi]

theorem degree_aux (hp : p.natDegree ≤ 2*l^3) (hd : d.natDegree ≤ 2*l^3)
    (hs : s.natDegree ≤ 2*l^4) (hq : q.natDegree ≤ 2*l^3)
    (hr : r.natDegree ≤ 2*l^4) (i : Box l) : (aux p d s q r i).natDegree ≤ 34*l^5 := by
  refine (natDegree_mul_le_of_le
    (natDegree_mul_le_of_le (degree_fill hp hq i.1.isLt.le)
      (degree_fill hd hq i.2.1.isLt.le)) (degree_fill hs hr i.2.2.isLt.le)).trans ?_
  unfold width
  apply le_of_eq (by ring)

variable {h t x y z : ℤ}

theorem mod_fill (hp : eval t p ≡ eval t q * x [ZMOD h]) {i : ℕ} (hi : i ≤ m) :
    eval t (p^i * q^(m-i)) ≡ eval t q ^ m * x^i [ZMOD h] := by
  rw [eval_mul, eval_pow, eval_pow]
  apply ((hp.pow i).mul_right _).trans
  rw [mul_pow, mul_right_comm, ← pow_add, Nat.add_sub_of_le hi]

theorem mod_aux (hp : eval t p ≡ eval t q * x [ZMOD h])
    (hd : eval t d ≡ eval t q * y [ZMOD h]) (hs : eval t s ≡ eval t r * z [ZMOD h])
    (i : Box l) :
    eval t (aux p d s q r i) ≡ (eval t q ^ width l * eval t q ^ width l *
      eval t r ^ l) * mon x y z i [ZMOD h] := by
  rw [aux, eval_mul, eval_mul]
  apply (((mod_fill hp i.1.isLt.le).mul (mod_fill hd i.2.1.isLt.le)).mul
    (mod_fill hs i.2.2.isLt.le)).trans
  unfold mon
  unfold Int.ModEq
  congr 1
  ring

theorem auxiliary (hl : 0 < l)
    (hp : p.natDegree ≤ 2*l^3) (hd : d.natDegree ≤ 2*l^3)
    (hs : s.natDegree ≤ 2*l^4) (hq : q.natDegree ≤ 2*l^3)
    (hr : r.natDegree ≤ 2*l^4) :
    ∃ a : Box l → ℤ, (∃ i, a i ≠ 0) ∧ ∀ {h t x y z : ℤ},
      InvertibleMod h (eval t q) → InvertibleMod h (eval t r) →
      eval t p ≡ eval t q * x [ZMOD h] →
      eval t d ≡ eval t q * y [ZMOD h] →
      eval t s ≡ eval t r * z [ZMOD h] →
      h ∣ ∑ i, a i * mon x y z i := by
  obtain ⟨a, he, hn⟩ := relation _ (degree_aux hp hd hs hq hr) (box_card l hl)
  refine ⟨a, hn, ?_⟩
  intro h t x y z hq' hr' hx hy hz
  exact eval_relation he
    (((hq'.pow _).mul (hq'.pow _)).mul (hr'.pow _)) (mod_aux hx hy hz)

end MirrorPeriods.Index
