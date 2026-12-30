module

public import MirrorPeriods.Independent

/-!
# Finite labelled row data and the two series in the original question

A row map ρ partitions all labels. The distinguished j is a label, so
its row in the notation (i,j) is ρ j. The auxiliary row variable at j
records the row sum in the true chart, and the ordinary exponent otherwise.
-/

@[expose] public section
noncomputable section
open MvPowerSeries Finset
namespace MirrorPeriods.Rows
open MirrorPeriods.Lattice Variables

variable {α β ι : Type} [Fintype α] [DecidableEq β]

def row (ρ : α → β) (i : β) : Finset α := univ.filter fun x => ρ x = i

@[simp] theorem mem_row {ρ : α → β} {i : β} {x : α} : x ∈ row ρ i ↔ ρ x = i := by
  simp [row]

variable [DecidableEq α]

def peers (ρ : α → β) (j : α) : Finset α := (row ρ (ρ j)).erase j

@[simp] theorem mem_peers {ρ : α → β} {j x : α} :
    x ∈ peers ρ j ↔ x ≠ j ∧ ρ x = ρ j := by simp [peers]

@[simp] theorem self_not_mem (ρ : α → β) (j : α) : j ∉ peers ρ j := by simp

theorem full_row (ρ : α → β) (j : α) :
    insert j (peers ρ j) = row ρ (ρ j) := insert_erase (by simp)

variable [Fintype β]

def others (ρ : α → β) (j : α) : Finset β := univ.erase (ρ j)

omit [DecidableEq α] [Fintype α] in
@[simp] theorem mem_others {ρ : α → β} {j : α} {i : β} :
    i ∈ others ρ j ↔ i ≠ ρ j := by simp [others]

def rest (ρ : α → β) (j : α) : QRing α :=
  ∏ i ∈ others ρ j, sub (row ρ i) Harmonic.geom

def denom (c : Chart) (ρ : α → β) (j : α) : Lattice.Ring α :=
  rowP c j (peers ρ j) * ∏ i ∈ others ρ j, (1 - vars ℤ (row ρ i))

def unprojected (c : Chart) (ρ : α → β) (j : α) : QRing α :=
  rowF c j (peers ρ j) * rest ρ j

def raw (ρ : α → β) (j : α) (e : ℕ → ℕ → ℚ) (k : Exp α) : ℚ :=
  value j (peers ρ j) e k * ∏ i ∈ others ρ j, multi (row ρ i) k

omit [DecidableEq α] [Fintype β] in
theorem regular_unit (ρ : α → β) (i : β) :
    rational (1 - vars ℤ (row ρ i)) * sub (row ρ i) Harmonic.geom = 1 := by
  rw [map_sub, map_one, rational_vars, geom_unit]

theorem inverse (c : Chart) (ρ : α → β) (j : α) :
    rational (denom c ρ j) * unprojected c ρ j = 1 := by
  rw [denom, unprojected, rest, map_mul, map_prod, mul_mul_mul_comm, row_unit,
    one_mul, ← prod_mul_distrib]
  exact prod_eq_one fun i _ => regular_unit ρ i

theorem denom_const (c : Chart) (ρ : α → β) (j : α) :
    constantCoeff (denom c ρ j) = 1 := by
  simp [denom, rowP_const, const_vars]

omit [DecidableEq α] [Fintype β] in
theorem disjoint (ρ : α → β) (s : Finset β) : (s : Set β).PairwiseDisjoint (row ρ) := by
  intro i _ k _ h
  exact Finset.disjoint_left.mpr fun _ hi hk => h ((mem_row.mp hi).symm.trans (mem_row.mp hk))

theorem other_local (ρ : α → β) (j : α) :
    Local ((others ρ j).biUnion (row ρ)) (rest ρ j)
      (fun k => ∏ i ∈ others ρ j, multi (row ρ i) k) :=
  Local.prod (fun i _ => Local.regular (row ρ i)) (disjoint ρ _)

theorem joined (ρ : α → β) (j : α) {e : ℕ → ℕ → ℚ} {F : QRing α}
    (h : Local (insert j (peers ρ j)) F (value j (peers ρ j) e)) (k : Exp α) :
    coeff k (F * rest ρ j) = raw ρ j e k := by
  rw [full_row] at h
  have hd : Disjoint (row ρ (ρ j)) ((others ρ j).biUnion (row ρ)) :=
    (disjoint_biUnion_right _ _ _).mpr fun i hi => disjoint ρ univ (mem_univ _) (mem_univ _)
      (mem_others.mp hi).symm
  have hs : k.support ⊆ row ρ (ρ j) ∪ (others ρ j).biUnion (row ρ) := by
    intro x _
    simp [mem_biUnion, em]
  exact ((h.mul (other_local ρ j) hd).coeffs k).trans (ite_eq_left hs)

theorem coeff_unprojected (c : Chart) (ρ : α → β) (j : α) (k : Exp α) :
    coeff k (unprojected c ρ j) = raw ρ j c.ordinary k :=
  joined ρ j (Local.ordinary c (self_not_mem ρ j)) k

theorem coeff_numerator (c : Chart) (ρ : α → β) (j : α) (k : Exp α) :
    coeff k (unprojected c ρ j * sub (peers ρ j) (signedLog c.sign)) =
      raw ρ j c.inserted k := by
  rw [unprojected, mul_right_comm]
  exact joined ρ j (Local.inserted c (self_not_mem ρ j)) k

end MirrorPeriods.Rows
