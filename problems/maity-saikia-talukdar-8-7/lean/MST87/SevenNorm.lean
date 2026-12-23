import MST87.SevenCube
import MST87.Euler

namespace MST87
open PowerSeries
noncomputable section
namespace Seven

theorem e_support : ∀ i, nsqr i → coeff i eta=0 := euler_support
theorem j_support : avoids (eta^3) := Jacobi.support

theorem piece_zero : piece 0 = base := by
  ext n
  rw [piece,map_neg,coeff_proj]
  split_ifs with h
  · obtain ⟨m,rfl⟩ := Nat.dvd_of_mod_eq_zero h
    rw [eta,euler_seventh,map_neg,neg_neg]
    rfl
  · rw [base_mono _ h,neg_zero]

theorem decomposition : -eta = base + piece 1 + piece 2 + piece 4 := by
  rw [←piece_zero]
  ext n
  by_cases h : nsqr n
  · simp [piece,e_support n h]
  · unfold nsqr at h
    rcases (show n%7=0 ∨ n%7=1 ∨ n%7=2 ∨ n%7=4 by omega) with r|r|r|r <;>
      simp [piece,r]

theorem product : piece 1 * piece 2 * piece 4 = base^3 := by
  have z := (cube_sections _ _ _ _ base_mono (piece_mono 1) (piece_mono 2) (piece_mono 4)).1
  rw [←decomposition,jacobi_zero,c0] at z
  apply mul_left_cancel₀ (show (6:PS) ≠ 0 by intro h; have q := congrArg constantCoeff h; rw [map_ofNat,map_zero] at q; omega)
  linear_combination -z

theorem class_one : base^2*piece 1 + base*piece 4^2 + piece 2^2*piece 4 = 0 := by
  have z := (cube_sections _ _ _ _ base_mono (piece_mono 1) (piece_mono 2) (piece_mono 4)).2.1
  rw [←decomposition,jacobi_one,c1] at z
  apply mul_left_cancel₀ (show (3:PS) ≠ 0 by intro h; have q := congrArg constantCoeff h; rw [map_ofNat,map_zero] at q; omega)
  linear_combination -z

def Needed : Prop := (4:PS) ∣ pick 7 0 (eta^14 * eta3^3) - sectionRhs

theorem all_of_section (p : Needed) (B n : ℕ) (hB : B=1365 ∨ B=2373 ∨ B=2877) :
    t (3528*n+B) ≡ 0 [ZMOD 512] :=
  finish e_support j_support p B hB n

end Seven

end
end MST87
