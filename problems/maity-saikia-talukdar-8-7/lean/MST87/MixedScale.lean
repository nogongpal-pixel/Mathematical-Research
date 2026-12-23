import MST87.Mixed
import MST87.QuintupleNorm

namespace MST87.Seven
open Finset PowerSeries Euler

private lemma triple_e (j : ℕ) (hj : j ≤ 7) (z : ℤ) : e 21 (3*j) z = 3*e 7 j z := by
  have h1 := Mixed.norm j (3*j) z 0 hj (by omega)
  have h2 := Mixed.norm j (3*j) 0 z hj (by omega)
  have h0 (a b : ℕ) : e a b 0 = 0 := by simp [e]
  simp only [h0, Nat.cast_zero, Nat.cast_mul, Nat.cast_ofNat] at h1 h2
  apply Int.ofNat_inj.mp
  push_cast
  linarith only [h2,h1]

private lemma triple_H (j : ℕ) (hj : j ≤ 7) :
    H 21 (3*j) = stretch 3 (by decide) (H 7 j) := by
  ext n
  rw [coeff_H, coeff_stretch]
  simp only [triple_e j hj]
  split_ifs with hn
  · rw [coeff_H]
    have h (z : ℤ) : n = 3*e 7 j z ↔ n/3 = e 7 j z := by omega
    simp_rw [h]
    symm
    apply sum_subset
    · intro z hz
      rw [mem_Icc] at hz ⊢
      omega
    · intro z _ hz
      exact if_neg fun he => hz (mem_Icc.mpr (e_bound 7 j (n/3) z (by decide) hj (by omega)))
  · exact sum_eq_zero fun z _ => if_neg (by omega)

private lemma comm (p : PS) :
    stretch 3 (by decide) (stretch 168 (by decide) p)
    = stretch 168 (by decide) (stretch 3 (by decide) p) := by
  ext n
  simp only [coeff_stretch, Nat.div_div_eq_div_mul]
  split_ifs <;> first | rfl | omega

theorem mixed_section :
    hh 1 * stretch 3 (by decide) (hh 3) - hh 3 * stretch 3 (by decide) (hh 2) +
    X^168 * (hh 2 * stretch 3 (by decide) (hh 1)) = 0 := by
  have h := congrArg (stretch 168 (by decide)) Mixed.relation
  change stretch 168 _ (H 7 1 * H 21 (3*3) - H 7 3 * H 21 (3*2) + X * (H 7 2 * H 21 (3*1))) = _ at h
  rw [triple_H _ (by decide), triple_H _ (by decide), triple_H _ (by decide)] at h
  simpa only [map_add,map_sub,map_mul,map_zero,stretch_X,hh,comm] using h

end MST87.Seven
