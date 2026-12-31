module

public import MirrorPeriods.TrianglesExtra.Candidates
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Cardinalities of the normalized polynomial spaces
-/

@[expose] public section
noncomputable section
open Multiset
namespace MirrorPeriods.Triangles.ZM

def Z (a b : ℕ) := Nat.card (Polys a b)

def Zstar (a b : ℕ) := Nat.card (SingletonPolys a b)

variable {n m u v : V} {f g h : LP} {a b k l x y : ℕ} {L R : Multiset ℕ} {c p : ℤ}

theorem card_Z (s : Sides a b) (hd : a ≠ b) : Z a b = Nat.card (Actual a b) := by
  exact Nat.card_congr (candidates s hd)

theorem card_Zstar (s : Sides a b) (hd : a ≠ b) : Zstar a b = Nat.card (ActualFull a b) := by
  exact Nat.card_congr (fullCandidates s hd)

theorem finite_polys (s : Sides a b) (hd : a ≠ b) : Finite (Polys a b) := by
  classical
  exact Finite.of_injective (candidates s hd) (candidates s hd).injective

theorem Z_le (s : Sides a b) (hd : a ≠ b) : Z a b ≤ count a b := by
  classical
  rw [card_Z s hd,count,← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective (fun z : Actual a b => z.val) Subtype.val_injective

theorem Zstar_le (s : Sides a b) (hd : a ≠ b) : Zstar a b ≤ fullCount a b := by
  classical
  rw [card_Zstar s hd,fullCount,← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective (fun z : ActualFull a b => z.val) Subtype.val_injective

theorem Zstar_le_Z (s : Sides a b) (hd : a ≠ b) : Zstar a b ≤ Z a b := by
  have := finite_polys s hd
  exact Nat.card_le_card_of_injective (fun z : SingletonPolys a b => z.val) Subtype.val_injective

theorem Zstar_eq (s : Sides a b) (hd : a ≠ b) :
    Zstar a b = Nat.card {z : Actual a b // z.val.val.1.parts = {a}} := by
  exact Nat.card_congr (Equiv.subtypeEquiv (candidates s hd) (fun _ => Iff.rfl))

end MirrorPeriods.Triangles.ZM
