module

public import MirrorPeriods.Translation

/-!
# The Cayley lattice and the sign constraints on its exponents

A relation in the extended configuration has one vector equation and
one scalar equation per row. The scalar equations recover all base
exponents from the nonbase ones.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace MirrorPeriods.AS
open MirrorPeriods.Lattice Variables Rows

variable {α β ι : Type} [Fintype α] [Fintype β] [DecidableEq β]

def CayleyRelation (a : α → ι → ℤ) (b : β → ι → ℤ) (ρ : α → β)
    (e : β ⊕ α → ℤ) : Prop :=
  (∑ x, e (.inr x) • a x) + (∑ i, e (.inl i) • b i) = 0 ∧
  ∀ i, e (.inl i) + ∑ x ∈ row ρ i, e (.inr x) = 0

def Signs (j : α) (e : β ⊕ α → ℤ) : Prop :=
  (∀ i, e (.inl i) ≤ 0) ∧ ∀ x, x ≠ j → 0 ≤ e (.inr x)

theorem group_rows (ρ : α → β) (b : β → ι → ℤ) (m : α → ℤ) :
    ∑ i, (∑ x ∈ row ρ i, m x) • b i = ∑ x, m x • b (ρ x) := by
  rw [← sum_fiberwise univ ρ (fun x => m x • b (ρ x))]
  refine sum_congr rfl fun i _ => ?_
  rw [row, Finset.sum_smul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

theorem cayley_iff (a : α → ι → ℤ) (b : β → ι → ℤ) (ρ : α → β) (m : α → ℤ) :
    CayleyRelation a b ρ (adjoin ρ m) ↔ relation (shifted a b ρ) m = 0 := by
  simp only [CayleyRelation, adjoin, relation, shifted, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Sum.elim_inr, Sum.elim_inl, neg_add_cancel, implies_true, and_true, neg_smul, sum_neg_distrib,
    smul_sub, sum_sub_distrib, group_rows]
  rw [sub_eq_add_neg]

theorem recover {a : α → ι → ℤ} {b : β → ι → ℤ} {ρ : α → β} {e : β ⊕ α → ℤ}
    (h : CayleyRelation a b ρ e) : adjoin ρ (fun x => e (.inr x)) = e :=
  funext <| Sum.rec (fun i => (eq_neg_of_add_eq_zero_left (h.2 i)).symm) (fun _ => rfl)

omit [Fintype β] in
theorem signs_iff (ρ : α → β) (j : α) (m : α → ℤ) :
    Signs j (adjoin ρ m) ↔ inCone .trueMap ρ j m := by
  simp only [Signs, adjoin, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Sum.elim_inl,
    Sum.elim_inr, neg_nonpos, inCone]
  refine ⟨fun h => ⟨h.2, h.1 _⟩, fun h => ⟨fun i => ?_, h.1⟩⟩
  by_cases hi : i = ρ j
  · exact hi.symm ▸ h.2
  · exact sum_nonneg fun x hx => h.1 x (fun he => hi ((mem_row.mp hx).symm.trans (congrArg ρ he)))

variable [DecidableEq α]

theorem exponents (a : α → ι → ℤ) (b : β → ι → ℤ) (ρ : α → β) (j : α) (e : β ⊕ α → ℤ) :
    CayleyRelation a b ρ e ∧ Signs j e ↔
    ∃ k : Exp α, weight .trueMap (shifted a b ρ) ρ j k = 0 ∧ inLambda ρ j k = e := by
  constructor
  · rintro ⟨hc, hs⟩
    have hm : inCone .trueMap ρ j (fun x => e (.inr x)) :=
      (signs_iff _ _ _).mp (by simpa only [recover hc] using hs)
    refine ⟨encode .trueMap ρ j (fun x => e (.inr x)), ?_⟩
    simp only [weight, inLambda, AddMonoidHom.comp_apply, decode_encode _ _ _ hm,
      ← cayley_iff, recover hc, hc, and_self]
  · rintro ⟨k, hk, rfl⟩
    exact ⟨(cayley_iff _ _ _ _).mpr hk, (signs_iff _ _ _).mpr (decode_mem _ _ _ _)⟩

end MirrorPeriods.AS
