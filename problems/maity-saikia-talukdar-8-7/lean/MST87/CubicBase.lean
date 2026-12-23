import MST87.Core
namespace MST87
open PowerSeries
noncomputable section

def AA (d : ℕ) : PS :=
  F (2*d) * F (3*d)^2 * invOfUnit (F d * F (6*d)) 1

def BB (d : ℕ) : PS :=
  F d * F (6*d)^2 * invOfUnit (F (2*d) * F (3*d)) 1

theorem AA_clear (d : ℕ) :
    AA d * (F d * F (6*d)) = F (2*d) * F (3*d)^2 := by
  rw [AA,mul_assoc,invOfUnit_mul _ _ (by simp), mul_one]

theorem BB_clear (d : ℕ) :
    BB d * (F (2*d) * F (3*d)) = F d * F (6*d)^2 := by
  rw [BB,mul_assoc,invOfUnit_mul _ _ (by simp), mul_one]

@[simp] lemma cc_AA (d : ℕ) : constantCoeff (AA d) = 1 := by
  simpa using congrArg constantCoeff (AA_clear d)

@[simp] lemma cc_BB (d : ℕ) : constantCoeff (BB d) = 1 := by
  simpa using congrArg constantCoeff (BB_clear d)

end
end MST87
