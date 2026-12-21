import PPEvenScale
import PPFacts
import PPShort

open Finset
namespace Four.Tower.PrimePower
open Centre Centered
variable {p : ℕ} [hp : Fact p.Prime]

/-- Interlace the odd and even denominator products. -/
private theorem twice_even (x : ℚ) (l : ℕ) :
    E (2*x) (2*l) = (∏ i ∈ range l, oddTerm x i)*E x l := by
  induction l with
  | zero => simp [E]
  | succ l ih =>
    rw [Nat.mul_succ, show 2*l+2=2*l+1+1 by omega, E_succ, E_succ, ih,
      E_succ, prod_range_succ]
    simp only [oddTerm, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have e : 1+(2*x)/(2*(l:ℚ)+1) = 1+x/(l+1/2) := by
      field_simp
    have d : 1+(2*x)/(2*(l:ℚ)+1+1) = 1+x/(l+1) := by
      field_simp; ring
    rw [e,d]
    ring

omit hp in
theorem redOne_ne_zero {q : ℚ} (hq : Reduced p q 1) : q ≠ 0 := by
  intro h
  rw [h] at hq
  obtain ⟨n,d,hd,he,hm⟩ := hq
  rw [zero_mul] at he
  have hn : n=0 := by exact_mod_cast he.symm
  rw [hn, Int.cast_zero, one_mul] at hm
  exact hd ((dvd_pow_self p (by decide : 4≠0)).trans ((ZMod.natCast_eq_zero_iff _ _).mp hm.symm))

/-- A half-odd-integer shift gives a nonzero lower product at every length. -/
theorem E_halfOdd_ne (z : ℤ) (hz : Odd z) (j : ℕ) : E ((z:ℚ)/2) j ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _ h
  have hi : (i:ℚ)+1 ≠ 0 := by positivity
  have he : 2*(i:ℚ)+2+z=0 := by
    field_simp at h
    linarith
  have he' : 2*(i:ℤ)+2+z=0 := by exact_mod_cast he
  obtain ⟨t,ht⟩ := hz
  omega

theorem odd_full_scale (h5 : 5 < p) {c : ℚ} {k : R p} (hc : Reduced p c k)
    (j : ℕ) (hne : E ((p:ℚ)*c) j ≠ 0) :
    ∃ z : ℚ, Reduced p z 1 ∧
      ∏ i ∈ range (p*j), oddTerm ((p:ℚ)^2*c) i = (∏ i ∈ range j, oddTerm ((p:ℚ)*c) i)*z := by
  obtain ⟨z,hz,he⟩ := even_full_scale h5 hc j
  have ht : Reduced p (2*c) (2*k) := by
    simpa only [Nat.cast_ofNat] using reduced_mul (Short.red_nat (p:=p) 2) hc
  obtain ⟨w,hw,hf⟩ := even_full_scale h5 ht (2*j)
  have hzi : Reduced p z⁻¹ 1 := by
    simpa using Short.red_inv hz isUnit_one
  refine ⟨w*z⁻¹, by simpa using reduced_mul hw hzi, ?_⟩
  rw [show p*(2*j) = 2*(p*j) by ring,
    show (p:ℚ)^2*(2*c)=2*((p:ℚ)^2*c) by ring,
    show (p:ℚ)*(2*c)=2*((p:ℚ)*c) by ring,
    twice_even, twice_even, he] at hf
  have h := redOne_ne_zero hz
  apply mul_right_cancel₀ hne
  apply mul_right_cancel₀ h
  calc
    _ = (∏ i ∈ range j, oddTerm ((p:ℚ)*c) i) * E ((p:ℚ)*c) j * w := by
      simpa only [mul_assoc] using hf
    _ = _ := by field_simp

end Four.Tower.PrimePower
