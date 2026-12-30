module

public import MirrorPeriods.Index.Quotient

/-!
# Counterexamples to Esser–Totaro 7.4 in both parities
-/

@[expose] public section
namespace MirrorPeriods.Index

theorem factor_159 : 53 ∣ defect 159 := by
  exact test (v := ⟨105,87,99⟩) (by decide +kernel) (by decide) (by decide)
theorem factor_254 : 499 ∣ defect 254 := by
  exact test (v := ⟨187,1252,37⟩) (by decide +kernel) (by decide) (by decide)
theorem factor_764 : 151 ∣ defect 764 := by
  exact test (v := ⟨283,61,361⟩) (by decide +kernel) (by decide) (by decide)
theorem factor_892 : 523 ∣ defect 892 := by
  exact test (v := ⟨196,235,1444⟩) (by decide +kernel) (by decide) (by decide)

theorem not_conjecture_7_4 : ¬Conjecture74 := by
  exact fun h => (by decide : ¬ (53:ℕ) ∣ 1) ((h 159 (by decide)) ▸ factor_159)

end MirrorPeriods.Index
