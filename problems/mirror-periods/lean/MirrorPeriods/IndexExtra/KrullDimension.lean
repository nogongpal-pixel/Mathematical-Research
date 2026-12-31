module

public import MirrorPeriods.IndexExtra.Codimension
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.KrullDimension.Regular
public import Mathlib.RingTheory.KrullDimension.Field

/-!
# The Krull dimension of the coordinate ring
-/

@[expose] public section
namespace MirrorPeriods.Index

open MvPolynomial Finset

variable {n : ℕ} {i : Coord n} {s t : Finset (Coord n)}

noncomputable def partialEval (v : Ambient n) (s : Finset (Coord n)) :
    ConePoly n →+* ConePoly n :=
  eval₂Hom C (fun j => if j ∈ s then C (v j) else X j)

theorem partialEval_X (v : Ambient n) (s : Finset (Coord n)) (j : Coord n) :
    partialEval v s (X j) = if j ∈ s then C (v j) else X j := by
  simp [partialEval]

theorem partialEval_C (v : Ambient n) (s : Finset (Coord n)) (c : ℂ) :
    partialEval v s (C c) = C c := by
  simp [partialEval]

theorem partialEval_comp (v : Ambient n) (h : s ⊆ t) :
    (partialEval v t).comp (partialEval v s) = partialEval v t := by
  ext j
  · simp [partialEval_C]
  by_cases hj : j ∈ s
  · simp [partialEval_X,hj,h hj,partialEval_C]
  simp [partialEval_X,hj]

theorem partialEval_diff (v : Ambient n) (s : Finset (Coord n)) (i : Coord n) :
    X i - C (v i) ∈ RingHom.ker (partialEval v s) ↔ i ∈ s := by
  rw [RingHom.mem_ker,map_sub,partialEval_X,partialEval_C,sub_eq_zero]
  split
  · simp_all
  rename_i hi
  have hne : (X i : ConePoly n) ≠ C (v i) := by
    intro he
    have hv := congrArg (eval (fun _ => v i + 1)) he
    simp at hv
  simp [hne,hi]

theorem partialEval_lt (v : Ambient n) (hi : i ∉ s) :
    RingHom.ker (partialEval v s) < RingHom.ker (partialEval v (insert i s)) := by
  apply lt_of_le_not_ge
  · intro p hp
    rw [RingHom.mem_ker] at hp ⊢
    rw [← partialEval_comp v (subset_insert i s),RingHom.comp_apply,hp,map_zero]
  intro h
  exact hi ((partialEval_diff v _ _).mp
    (h ((partialEval_diff v _ _).mpr (mem_insert_self i s))))

theorem partialEval_prime (v : Ambient n) (s : Finset (Coord n)) :
    (RingHom.ker (partialEval v s)).IsPrime := RingHom.ker_isPrime _

attribute [local instance] partialEval_prime

theorem partialEval_height (v : Ambient n) (s : Finset (Coord n)) :
    (s.card:ℕ∞) ≤ (RingHom.ker (partialEval v s)).height := by
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert i s hi ih =>
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    exact (add_le_add_left ih 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime
      (partialEval_lt v hi))

theorem partialEval_univ (v : Ambient n) :
    partialEval v univ = C.comp (eval v) := by
  ext j <;> simp [partialEval_X,partialEval_C]

theorem polynomial_dimension (hn : 2 ≤ n) :
    ringKrullDim (ConePoly n) = n + 2 := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_isField (Field.toIsField ℂ),Nat.card_eq_fintype_card,coord_size hn]
  simp

theorem point_height (hn : 2 ≤ n) (v : Ambient n) :
    ((RingHom.ker (partialEval v univ)).height : WithBot ℕ∞) = ringKrullDim (ConePoly n) := by
  apply le_antisymm Ideal.height_le_ringKrullDim_of_isPrime
  rw [polynomial_dimension hn]
  have h := partialEval_height v univ
  rw [card_univ,coord_size hn] at h
  simpa using WithBot.coe_le_coe.mpr h

theorem dimension_succ (hn : 2 ≤ n) :
    ringKrullDim (ConeRing n) + 1 = n + 2 := by
  obtain ⟨x,_⟩ := free_point hn
  rw [← polynomial_dimension hn]
  apply Module.ringKrullDim_quotient_add_one_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero (equation_ne hn)) (point_height hn x.coord)
  rw [RingHom.mem_ker,partialEval_univ,RingHom.comp_apply,eval_equation,x.equation,map_zero]

theorem cone_dimension (hn : 2 ≤ n) :
    ringKrullDim (ConeRing n) = n + 1 := by
  have h := dimension_succ hn
  rw [show (2:WithBot ℕ∞) = 1+1 from one_add_one_eq_two.symm,← add_assoc] at h
  generalize ringKrullDim (ConeRing n) = d at h ⊢
  induction d using WithBot.recBotCoe with
  | bot =>
    simp at h
    exact False.elim ((show (((n:ℕ∞)+1+1):WithBot ℕ∞) ≠ ⊥ from WithBot.coe_ne_bot) h.symm)
  | coe m =>
    change (m:WithBot ℕ∞) + ((1:ℕ∞):WithBot ℕ∞) =
      ((n:ℕ∞):WithBot ℕ∞) + ((1:ℕ∞):WithBot ℕ∞) + ((1:ℕ∞):WithBot ℕ∞) at h
    rw [← WithBot.coe_add,← WithBot.coe_add,← WithBot.coe_add,WithBot.coe_eq_coe] at h
    have hm := (ENat.addLECancellable_of_ne_top (by decide : (1:ℕ∞) ≠ ⊤)).inj_left.mp h
    rw [hm]; simp

end MirrorPeriods.Index
