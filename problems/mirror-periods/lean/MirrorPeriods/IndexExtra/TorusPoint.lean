module

public import MirrorPeriods.IndexExtra.Cone
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# A point of the hypersurface with every coordinate nonzero
-/

@[expose] public section
namespace MirrorPeriods.Index

open Polynomial Finset

variable {n : ℕ}

noncomputable def testPoint (i : Position n) (t : ℂ) : Ambient n :=
  fun j => if j = .inr i then t else 1

theorem term_testPoint (p : Position n) (t : ℂ) (j : Coord n) :
    termAt (testPoint (arrowTarget p) t) j = 1 +
      (if j = .inr (arrowTarget p) then t^exponentAt (arrowTarget p)-1 else 0) +
      (if j = .inr p then t-1 else 0) := by
  rcases j with s|i
  · simp [termAt,testPoint]
  by_cases h : i=p
  · subst i
    simp [termAt,testPoint, Ne.symm (target_ne p)]
  by_cases ht : i=arrowTarget p
  · subst i
    simp [termAt,testPoint,target_ne]
  simp [termAt,testPoint,h,ht,target_injective.eq_iff]

theorem potential_testPoint (hn : 2 ≤ n) (p : Position n) (t : ℂ) :
    potential (testPoint (arrowTarget p) t) =
      t^exponentAt (arrowTarget p)+(t+(n:ℂ)) := by
  simp [potential,term_testPoint,sum_add_distrib,coord_size hn]
  ring

theorem nonzero_root (hn : 2 ≤ n) {a : ℕ} (ha : 2 ≤ a) :
    ∃ t : ℂ, t ≠ 0 ∧ t^a+(t+(n:ℂ)) = 0 := by
  let f : ℂ[X] := X^a + (X+C (n:ℂ))
  have hdeg : 0 < f.natDegree := by
    have hl : (X+C (n:ℂ)).natDegree ≤ 1 := (natDegree_add_le _ _).trans (by simp)
    unfold f
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow]; omega),natDegree_X_pow]
    omega
  obtain ⟨t,ht⟩ := Complex.exists_root (natDegree_pos_iff_degree_pos.mp hdeg)
  have hv : t^a+(t+(n:ℂ)) = 0 := by simpa [IsRoot,f] using ht
  refine ⟨t,?_,hv⟩
  rintro rfl
  have ha0 : a ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  simp [zero_pow ha0,hn0] at hv

theorem torus_point (hn : 2 ≤ n) : ∃ x : Cone n, ∀ i, x.coord i ≠ 0 := by
  let p := firstSlot n
  obtain ⟨t,ht,he⟩ := nonzero_root hn (exponent_large (arrowTarget p))
  let v := testPoint (arrowTarget p) t
  have hz : ∀ i, v i ≠ 0 := fun i => by unfold v testPoint; split <;> simp [ht]
  have hne : v ≠ 0 := fun h => hz (.inr p) (congrFun h _)
  exact ⟨⟨v,(potential_testPoint hn p t).trans he,hne⟩,hz⟩

theorem free_point (hn : 2 ≤ n) : ∃ x : Cone n, OffPairs x.coord := by
  obtain ⟨x,hx⟩ := torus_point hn
  exact ⟨x,.inr (firstSlot n),fun i _ => hx i⟩

theorem toric_faithful (hn : 2 ≤ n) (a : Toric n)
    (ha : ∀ x : Hypersurface n, a • x = x) : a = 1 := by
  obtain ⟨x,hx⟩ := torus_point hn
  have hs : Function.Surjective (project n) := QuotientGroup.mk'_surjective _
  obtain ⟨g,rfl⟩ := hs a
  have ht := ha (point x)
  rw [point_project] at ht
  obtain ⟨z,hz⟩ := (point_eq _ _).mp ht
  apply (project_scaling g).mpr
  refine ⟨z,?_⟩
  funext i
  exact Units.ext (mul_right_cancel₀ (hx i) (congrFun (congrArg Cone.coord hz.symm) i))

end MirrorPeriods.Index
