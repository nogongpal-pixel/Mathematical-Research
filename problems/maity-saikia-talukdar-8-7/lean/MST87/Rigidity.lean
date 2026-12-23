import MST87.Parity
import MST87.Stretch
namespace MST87
noncomputable section
open PowerSeries Finset
abbrev dbl := stretch 2 (by decide)

theorem double_rigid (D U V : PS) (hz : constantCoeff D = 0) (hu : constantCoeff U ≠ 0)
    (h : D * U = dbl D * V) : D = 0 := by
  ext n
  rw [map_zero]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simpa [hn] using hz
    have hr : coeff n (dbl D * V) = 0 := by
      rw [coeff_mul]
      refine sum_eq_zero fun p hp => ?_
      rw [mem_antidiagonal] at hp
      simp [dbl,coeff_stretch,ih (p.1/2) (by omega)]
    rw [← h,coeff_mul,sum_eq_single (n,0)] at hr
    · exact (mul_eq_zero.mp hr).resolve_right (by simpa using hu)
    · intro p hp hne
      rw [mem_antidiagonal] at hp
      simp [ih p.1 (by exact lt_of_le_of_ne (by omega) (fun e => hne (Prod.ext e (by omega))))]
    · simp

theorem cc_phi (d : ℕ) (hd : 0 < d) : constantCoeff (phi d) = 1 := by
  simp [phi,show d ≠ 0 by omega, ← coeff_zero_eq_constantCoeff,cn2]

theorem cc_theta (d : ℕ) (hd : 0 < d) : constantCoeff (theta d) = 1 := by
  simp [theta,show d ≠ 0 by omega, ← coeff_zero_eq_constantCoeff,cn2]

theorem duplication_aux (a b c : PS) (ha : a+b=2*c) (k : PS) (hb : a*b=k^2) :
    a^2+b^2 = 4*c^2-2*k^2 := by
  linear_combination (a+b+2*c)*ha - 2*hb

theorem FC (d : ℕ) : F d ≠ 0 :=
  fun h => by simpa using congrArg constantCoeff h

theorem dup_of_pair (a b c d x : PS) (h1 : a+b=2*x) (h2 : a*b=d^2)
    :
    a^2+b^2-2*c^2 = -(2*(c^2+d^2-2*x^2)) := by
  linear_combination duplication_aux a b x h1 d h2

theorem psi_aux (a b c d r s x q : PS) (hn : q ≠ 0)
    (hs : a^2+b^2=2*c^2) (hp : a*b=d^2)
    (h₁ : a-b=4*q*r) (h₂ : c-d=4*q^2*s) (h₃ : c+d=2*x) :
    r^2=x*s := by
  apply mul_left_cancel₀ (show (16:PS)*q^2 ≠ 0 by exact mul_ne_zero (fun h0 => by have := congrArg constantCoeff h0; rw [map_ofNat, map_zero] at this; contradiction) (pow_ne_zero _ hn))
  linear_combination hs - 2*hp - (a-b+4*q*r)*h₁ + 2*(c+d)*h₂ + 8*q^2*s*h₃

theorem psi_prod_aux (p r a b c w : PS)
    (h : p^2=w*r) (hh : w * a^2 * c^2 = b^5) :
    (p*a-b^2) * ((p*a+b^2)*b) = (r*b-c^2) * (w*a^2) := by
  linear_combination (a^2*b)*h + hh

end
end MST87
