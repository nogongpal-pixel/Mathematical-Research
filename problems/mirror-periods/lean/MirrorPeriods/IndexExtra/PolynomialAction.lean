module

public import MirrorPeriods.IndexExtra.Potential

/-!
# Full diagonal stabilizer of the weighted polynomial
-/

@[expose] public section
namespace MirrorPeriods.Index

variable {n : ℕ}

/-- A point supported exactly on the variables of one monomial. -/
noncomputable def probe : Coord n → Ambient n
  | .inl s => fun j => if j = .inl s then 1 else 0
  | .inr i => fun j => if j = .inr i ∨ j = .inr (arrowTarget i) then 1 else 0

theorem term_probe (j k : Coord n) : termAt (probe j) k = if k = j then 1 else 0 := by
  rcases j with s|i <;> rcases k with t|k
  · by_cases h : t=s <;> simp [termAt,probe,h]
  · simp [termAt,probe]
  · simp [termAt,probe]
  by_cases hk : k=i
  · subst k
    simp [termAt,probe]
  by_cases ht : k = arrowTarget i
  · subst k
    simp [termAt,probe,target_twice_ne,target_ne]
  have he : exponentAt k ≠ 0 := by have := exponent_large k; omega
  simp [termAt,probe,hk,ht,zero_pow he]

theorem potential_probe (j : Coord n) : potential (probe j) = 1 := by
  simp [potential,term_probe]

theorem translated_probe (f : Coord n → ℂˣ) (j : Coord n) :
    potential (translate f (probe j)) = (scalarAt f j:ℂ) := by
  simp [potential,term_translate,term_probe]

theorem homogeneous_iff (f : Coord n → ℂˣ) (c : ℂˣ) :
    Homogeneous f c ↔ ∀ x, potential (translate f x) = (c:ℂ) * potential x := by
  refine ⟨fun h => h.potential, ?_⟩
  intro h j
  have ht := h (probe j)
  rw [translated_probe,potential_probe,mul_one] at ht
  exact Units.ext ht

theorem preserves_iff (g : DiagonalData n) :
    Preserves g ↔ (n%2 = 1 → g.1 = 1) ∧
      ∀ x, potential (translate (actionFactor g) x) = potential x := by
  constructor
  · intro hg
    exact ⟨fun h => no_square h ⟨g,hg⟩, potential_fixed ⟨g,hg⟩⟩
  rintro ⟨ho,he⟩
  have hs : Homogeneous (actionFactor g) 1 := by
    rw [homogeneous_iff]
    simpa using he
  refine ⟨?_,fun i => hs (.inr i)⟩
  by_cases h : n%2=1
  · rw [ho h,one_zpow]
  have hh := hs (.inl (squareSlot h))
  rw [multiplier_even h]
  simpa [scalarAt,actionFactor] using hh

def assemble (f : Coord n → ℂˣ) : DiagonalData n :=
  (if h : n%2 = 1 then 1 else f (.inl (squareSlot h)),fun i => f (.inr i))

theorem assemble_factor (f : Coord n → ℂˣ) : actionFactor (assemble f) = f := by
  funext j
  cases j with
  | inl s =>
    have hs := isolated_even s
    simp only [actionFactor,assemble,dite_eq_right hs]
    have hh : squareSlot hs = s := by
      apply Fin.ext
      have h := s.isLt
      have hh : s.val < 1 := h.trans_le (by split <;> decide)
      change 0 = s.val; omega
    rw [hh]
  | inr i => rfl

noncomputable def representation (n : ℕ) : Diagonal n →* (Coord n → ℂˣ) where
  toFun g := actionFactor g.val
  map_one' := by
    funext j; cases j <;> rfl
  map_mul' := by
    intro g h; funext j; cases j <;> rfl

theorem representation_injective (n : ℕ) : Function.Injective (representation n) := by
  intro g h hgh
  apply diag_ext
  · by_cases ho : n%2 = 1
    · exact (no_square ho g).trans (no_square ho h).symm
    exact congrFun hgh (.inl (squareSlot ho))
  exact congrFun hgh (.inr (firstSlot n))

theorem representation_range (f : Coord n → ℂˣ) :
    f ∈ (representation n).range ↔ ∀ x, potential (translate f x) = potential x := by
  constructor
  · rintro ⟨g,rfl⟩
    exact potential_fixed g
  intro hf
  have hh : Preserves (assemble f) := by
    rw [preserves_iff,assemble_factor]
    exact ⟨fun h => by simp [assemble,h],hf⟩
  exact ⟨⟨assemble f,hh⟩,assemble_factor f⟩

theorem project_scaling (g : Diagonal n) :
    project n g = 1 ↔ ∃ z : ℂˣ, representation n g = scaleFactor z := by
  rw [project_trivial]
  constructor
  · rintro ⟨z,hz,ht⟩
    refine ⟨z,?_⟩
    funext j
    exact Sum.rec (fun s => hz (isolated_even s)) ht j
  rintro ⟨z,hz⟩
  exact ⟨z,fun h => congrFun hz (.inl (squareSlot h)),fun i => congrFun hz (.inr i)⟩

end MirrorPeriods.Index
