import KS.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith

namespace KS
open Finset
noncomputable section
variable {α β : Type}

def Counts (G : Series) (P : α → Prop) (w : α → ℕ) : Prop :=
  ∀ n : ℕ, ∃ s : Finset α, (∀ x, x ∈ s ↔ P x ∧ w x = n) ∧ cf n G = (s.card : ℤ)

theorem Counts.mul {G H : Series} {P : α → Prop} {Q : β → Prop}
    {w : α → ℕ} {v : β → ℕ} (g : Counts G P w) (h : Counts H Q v) :
    Counts (G * H) (fun x : α × β => P x.1 ∧ Q x.2) (fun x => w x.1 + v x.2) := by
  classical
  intro n
  choose a ha ea using g
  choose b hb eb using h
  let f := fun x : ℕ × ℕ => a x.1 ×ˢ b x.2
  have hd : Set.PairwiseDisjoint (↑(antidiagonal n) : Set (ℕ × ℕ)) f := by
    intro i _ j _ hij
    refine disjoint_left.mpr ?_
    intro t hi hj
    simp only [f, mem_product, ha, hb] at hi hj
    exact hij (Prod.ext (hi.1.2.symm.trans hj.1.2) (hi.2.2.symm.trans hj.2.2))
  refine ⟨(antidiagonal n).biUnion f, ?_, ?_⟩
  · intro x
    simp only [mem_biUnion, f, mem_product, ha, hb, mem_antidiagonal]
    exact ⟨fun ⟨i, r, a', b'⟩ => ⟨⟨a'.1, b'.1⟩, by rw [a'.2,b'.2,r]⟩,
      fun ⟨⟨a',b'⟩,r⟩ => ⟨(w x.1,v x.2),r,⟨a',rfl⟩,b',rfl⟩⟩
  · rw [card_biUnion hd, cf, PowerSeries.coeff_mul]
    simp only [f, card_product, Nat.cast_sum, Nat.cast_mul, ← ea, ← eb]

theorem countS : Counts S (fun i : ℕ => 0 < i) (fun i => i^2) := by
  intro n
  by_cases h : 0 < n ∧ n.sqrt^2=n
  · refine ⟨{n.sqrt}, ?_, by simp [cf,S,sq,h]⟩
    intro x
    rw [mem_singleton]
    exact ⟨fun he => by rw [he]; exact ⟨Nat.pos_of_ne_zero (fun e => by simp [e] at h; omega),h.2⟩,
      fun g => by dsimp at g; rw [← g.2, pow_two, Nat.sqrt_eq]⟩
  · refine ⟨∅, ?_, by simp [cf,S,sq,h]⟩
    intro x
    simp only [Finset.notMem_empty, false_iff]
    rintro ⟨hx,rfl⟩
    exact h ⟨Nat.pow_pos hx, by simp only [pow_two, Nat.sqrt_eq]⟩

def T : Series := 1+2*S
theorem countT : Counts T (fun _ : ℤ => True) (fun i => i.natAbs^2) := by
  intro n
  have ht : cf n T = (if n=0 then 1 else 0) + 2 * sq n := by
    simp only [cf,T, two_mul, map_add, PowerSeries.coeff_one,S,PowerSeries.coeff_mk]
  by_cases hz : n = 0
  · subst n
    exact ⟨{0}, fun x => by simp, by simp [ht,sq]⟩
  by_cases h : n.sqrt^2=n
  · have hpos : 0 < n.sqrt := by
      by_contra! he
      rw [show n.sqrt=0 by omega] at h
      simp [Ne.symm hz] at h
    refine ⟨{(n.sqrt:ℤ),-(n.sqrt:ℤ)},?_,?_⟩
    · intro x
      simp only [mem_insert, mem_singleton, true_and]
      constructor
      · rintro (rfl|rfl) <;> simpa using h
      · intro he
        have e : x.natAbs = n.sqrt := by rw [← he, pow_two, Nat.sqrt_eq]
        omega
    · rw [ht,card_insert_of_notMem (by simp;omega), card_singleton]
      simp [sq,h,Nat.pos_of_ne_zero hz,hz]
  · refine ⟨∅, ?_, by simp [ht,sq,h,hz]⟩
    intro x
    simp only [Finset.notMem_empty,true_and,false_iff]
    intro he
    apply h
    rw [← he]; simp only [pow_two, Nat.sqrt_eq]

theorem signed_coeff (n k : ℕ) : cf n (A^k) = (-1)^n * cf n (S^k) := by
  have e : A = PowerSeries.rescale (-1:ℤ) S := by
    ext j
    simp [A,S,a,PowerSeries.coeff_rescale]
  rw [e,← map_pow, cf,PowerSeries.coeff_rescale]
end
end KS
