import MST87.MixedLattice
import MST87.QuintupleBase
namespace MST87.Mixed
open PowerSeries Finset MST87.Euler KS.Jacobi
noncomputable section

private def truncH (A B n : ℕ) : PS :=
  ∑ z ∈ idx n, C ((-1:ℤ)^z.natAbs) * X^(e A B z)

lemma coeff_truncH (A B n : ℕ) (ha : 0<A) (hb : B≤A) :
    Agree n (H A B) (truncH A B n) := by
  intro j hj
  rw [KS.cf,KS.cf,coeff_H,truncH,map_sum]
  simp only [coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero]
  exact sum_subset (fun i hi => by simp only [idx,mem_Icc] at *; omega)
    (fun z _ hz => if_neg fun he => hz (mem_Icc.mpr (e_bound A B j z ha hb he.ge)))

private lemma parity (x y : ℤ) : (-1:ℤ)^x.natAbs * (-1:ℤ)^y.natAbs =
    if (x+y)%2=0 then 1 else -1 := by
  rw [←pow_add]
  split_ifs with h
  · exact Even.neg_one_pow (even_iff_two_dvd.mpr (by omega))
  · exact Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))

private lemma coeff_pair (n d a b : ℕ) (x y : ℤ) :
    coeff n ((X:PS)^d * (C ((-1:ℤ)^x.natAbs)*X^a * (C ((-1:ℤ)^y.natAbs)*X^b))) =
      (if d+a+b=n ∧ (x+y)%2=0 then 1 else 0) -
      (if d+a+b=n ∧ (x+y)%2=1 then 1 else 0) := by
  rw [show (X:PS)^d * (C ((-1:ℤ)^x.natAbs)*X^a * (C ((-1:ℤ)^y.natAbs)*X^b)) =
      C ((-1:ℤ)^x.natAbs * (-1:ℤ)^y.natAbs) * X^(d+a+b) by
       rw [map_mul,pow_add,pow_add];ring, coeff_C_mul, coeff_X_pow,parity]
  split_ifs <;> omega

theorem signed_count (A B d n : ℕ) (ha : A≤7) (hb : B≤21) :
    coeff n ((X:PS)^d * (H 7 A * H 21 B)) =
      (#(pairs A B d n 0):ℤ) - (#(pairs A B d n 1):ℤ) := by
  have hh := (Agree.refl ((X:PS)^d)).mul
     ((coeff_truncH 7 A n (by decide) ha).mul (coeff_truncH 21 B n (by decide) hb))
  rw [← KS.cf,hh n le_rfl,KS.cf,truncH,truncH,pairs,pairs,←sum_boole,←sum_boole,
      ←sum_sub_distrib,sum_product]
  simp only [sum_mul,mul_sum, map_sum, coeff_pair]
  exact sum_comm

theorem relation : H 7 1 * H 21 9 - H 7 3 * H 21 6 + X * (H 7 2 * H 21 3) = 0 := by
  ext n
  have ha := signed_count 1 9 0 n (by decide) (by decide)
  have hb := signed_count 3 6 0 n (by decide) (by decide)
  have hc := signed_count 2 3 1 n (by decide) (by decide)
  rw [pow_zero,one_mul] at ha hb
  rw [pow_one] at hc
  rw [map_add,map_sub,ha,hb,hc,map_zero]
  have h1 := card_ab n
  have h2 := card_bc n
  have h3 := card_ca n
  unfold a b c at *
  omega

end
end MST87.Mixed

