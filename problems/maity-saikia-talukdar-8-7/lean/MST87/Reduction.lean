import MST87.Framework
import MST87.Cusp
import MST87.Orbit

/-!
The 4080 tests for each class suffice under a general analytic criterion
and a coefficient comparison. No numerical or analytic oracle is registered.
-/
namespace MST87

theorem scaled_nonneg (x y : ℕ) : 0 ≤ scaled exponents x y := by
  simpa [scaled, exponents, cuspNumerator] using cusp_nonneg x y

theorem member_iff (j : ℕ) : Member 882 341 6 j ↔ Selected j :=
  (orbit_criterion j).trans (orbit j)

theorem transform (n j : ℕ) : 4*(882*n+j)+1 = 3528*n+(4*j+1) := by omega

theorem residue_iff (b : ℕ) : Residue b ↔ ∃ j, Selected j ∧ b = 4*j+1 :=
  ⟨fun h => match h with
    | .inl h₁ => ⟨341, Or.inl rfl, h₁⟩
    | .inr (.inl h₂) => ⟨593, Or.inr (Or.inl rfl), h₂⟩
    | .inr (.inr h₃) => ⟨719, Or.inr (Or.inr rfl), h₃⟩,
   fun ⟨j,h,e⟩ => by
     have h₀ : j = 341 ∨ j = 593 ∨ j = 719 := h
     show b = 1365 ∨ b = 2373 ∨ b = 2877
     omega⟩

theorem finite_reduction {a : Powers → ℕ → ℤ} {t : ℕ → ℤ}
    (criterion : FiniteCriterion a)
    (compare : ∀ i, a exponents i ≡ t (4*i+1) [ZMOD 512]) :
    AllIndices t ↔ Initial t :=
  ⟨fun h b hb n _ => h b hb n,
   fun h =>
    have start : Member 882 341 6 341 := (member_iff 341).mpr (Or.inl rfl)
    have minimal : ∀ j, Member 882 341 6 j → 341 ≤ j := fun j hj =>
      orbit_min.2 j ((orbit_criterion j).mp hj)
    have eqv : ∀ n j, a exponents (882*n+j) ≡ t (3528*n+(4*j+1)) [ZMOD 512] :=
      fun n j => (transform n j) ▸ compare (882*n+j)
    have finite_check : ∀ j, Member 882 341 6 j → ∀ n, Within 882 6 255 341 n →
        a exponents (882*n+j) ≡ 0 [ZMOD 512] :=
      fun j hj n hn => (eqv n j).trans (h _ ((residue_iff _).mpr
        ⟨j, (member_iff j).mp hj, rfl⟩) n ((bound_exact n).mp hn))
    have result := criterion exponents 882 341 6 255 341 512 parameters
      scaled_nonneg start minimal (by decide) finite_check
    fun b hb n => (residue_iff b).mp hb |>.elim fun j ⟨hj,e⟩ =>
      e.symm ▸ ((eqv n j).symm.trans (result j ((member_iff j).mpr hj) n))⟩

end MST87
