import MST87.EulerCoeff
import Mathlib.Tactic.IntervalCases
import MST87.JacobiSum
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
/-!
Jacobi's cubic theta identity by first moments of the finite q-binomial
sum. No analytic differentiation is needed. The two indices -i and i+1
give coefficient (-1)^i (2i+1) at i(i+1)/2. The scaled product
(X^d F(24d))³ thus lies on d*3*(2i+1)². In residue zero modulo 7,
i = 7j+3 and the coefficient changes by a factor of -7.
-/
namespace MST87.Jacobi
open PowerSeries Finset MST87.Euler
noncomputable section
def tri (i : ℕ) := i*(i+1)/2

lemma twice_tri (i : ℕ) : 2 * tri i = i*(i+1) := by
  have h : 2 ∣ i*(i+1) := by
    rcases Nat.even_or_odd i with h|h
    · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp h) _
    · exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp h.add_one) _
  exact Nat.mul_div_cancel' h

lemma tri_le (i : ℕ) : i ≤ tri i := by
  have e := twice_tri i
  nlinarith [Nat.le_self_pow (n:=2) (by decide) i]

private lemma tri_iff (i : ℕ) (z : ℤ) :
    tri i = e 1 0 z ↔ z = -(i:ℤ) ∨ z = i+1 := by
  have h : ((i:ℤ))*((i:ℤ)+1) = 2*tri i := by exact_mod_cast (twice_tri i).symm
  have ez : z*(z-1) = 2*(e 1 0 z:ℤ) := by
    have hp : 0 ≤ z*(z-1) := by
      rcases le_or_gt z 0 with he|he
      · exact mul_nonneg_of_nonpos_of_nonpos he (by omega)
      · exact mul_nonneg (by omega) (by omega)
    have hd : 2 ∣ z*(z-1) := by
      have h : 2 ∣ z ∨ 2 ∣ z-1 := by omega
      exact h.elim (fun he => dvd_mul_of_dvd_left he _) (fun he => dvd_mul_of_dvd_right he _)
    simp only [e,Nat.cast_zero,Nat.cast_one,zero_mul,one_mul,add_zero,
       Int.toNat_of_nonneg (Int.ediv_nonneg hp (show (0:ℤ) ≤ 2 by decide)), Int.mul_ediv_cancel' hd]
  rw [show tri i = e 1 0 z ↔ (z+i)*(z-i-1)=0 from by
    rw [show (z+i)*(z-i-1)=z*(z-1)-i*((i:ℤ)+1) by ring, h, ez]
    omega, mul_eq_zero]
  omega

private lemma tri_has (z : ℤ) : ∃ i, tri i = e 1 0 z := by
  rcases le_or_gt z 0 with h|h
  · exact ⟨(-z).toNat, (tri_iff _ _).mpr (Or.inl (by omega))⟩
  · exact ⟨(z-1).toNat, (tri_iff _ _).mpr (Or.inr (by omega))⟩

lemma tri.eq (i : ℕ) : 3+24*tri i = 3*(2*i+1)^2 := by
  nlinarith [twice_tri i]

theorem coeff_sum (n : ℕ) :
    coeff n (F 1 ^ 3) =
      - ∑ z ∈ Icc (-((3*n+3:ℕ):ℤ)) (3*n+3:ℕ), z *
          (if n = e 1 0 z then (-1:ℤ)^z.natAbs else 0) := by
  let a : KS.Jacobi.Agree n (F 1) (f (3*n+2) 1) :=
    fun _ h => F_stable (by decide) (by omega)
  let b : KS.Jacobi.Agree n (F 1) (f (3*n+3) 1) :=
    fun _ h => F_stable (by decide) (by omega)
  have hi := ((a.mul b).mul (KS.Jacobi.Agree.refl (F 1))) n le_rfl
  change coeff n (F 1 * F 1 * F 1) = coeff n (f (3*n+2) 1 * f (3*n+3) 1 * F 1) at hi
  have hs := congrArg (fun p => coeff n (p * F 1)) (first_moment (3*n+2) (3*n+3))
  simp only [sum_mul,map_sum,neg_mul,map_neg] at hs
  rw [pow_succ,sq,hi, ←neg_neg (coeff n _), ←hs]
  refine congrArg Neg.neg (sum_congr rfl fun z hz => ?_)
  rw [mul_assoc,show (z:PS) = PowerSeries.C z from by simp,
      coeff_C_mul, coeff_w 1 0 _ _ z (by decide) (by decide) (by omega) hz]

theorem coeff_off (m : ℕ) (h : ∀ i : ℕ, m ≠ tri i) :
    coeff m (F 1 ^ 3) = 0 := by
  rw [coeff_sum, neg_eq_zero]
  refine sum_eq_zero (fun z _ => ?_)
  obtain ⟨i,hi⟩ := tri_has z
  rw [← hi, if_neg (h i),mul_zero]

theorem coeff_at (i : ℕ) :
    coeff (tri i) (F 1 ^ 3) = (-1:ℤ)^i * (2*i+1) := by
  have h0 := tri_le i
  let M := Icc (-((3*tri i+3:ℕ):ℤ)) ((3*tri i+3:ℕ):ℤ)
  have hn : -(i:ℤ) ∈ M := by simp only [M,mem_Icc];omega
  have hp : (i:ℤ)+1 ∈ M := by simp only [M,mem_Icc];omega
  let s : ℤ → ℤ := fun z => z * (-1:ℤ)^z.natAbs
  have sum : ∀ z : ℤ,
      z * (if tri i = e 1 0 z then (-1:ℤ)^z.natAbs else 0) =
        (if z = -(i:ℤ) then s z else 0) + (if z = i+1 then s z else 0) := by
    intro z
    simp only [tri_iff,s]
    split_ifs <;> omega
  rw [coeff_sum]
  simp only [sum,sum_add_distrib]
  change -((∑ z ∈ M, if z = -(i:ℤ) then s z else 0) +
    (∑ z ∈ M, if z = ↑i+1 then s z else 0)) = _
  rw [sum_ite_eq' M (-(i:ℤ)),sum_ite_eq' M ((i:ℤ)+1),if_pos hn, if_pos hp]
  simp only [s, Int.natAbs_neg,Int.natAbs_natCast,
    show ((i:ℤ)+1).natAbs = i+1 by omega, pow_succ]
  ring

def cubic (d : ℕ) : PS := ((X:PS)^d * F (24*d))^3

lemma coeff_scaled (d : ℕ) (hd : 0 < d) (n : ℕ) :
    coeff (d*3+24*d*n) (cubic d) = coeff n (F 1^3) := by
  have p : stretch (24*d) (by omega) (F 1) = F (24*d) := by
    simpa only [mul_one] using stretch_F (24*d) (by omega) 1 (by decide)
  rw [cubic,mul_pow, ←pow_mul,coeff_X_pow_mul',if_pos (by omega),
    Nat.add_sub_cancel_left, ←p, ←map_pow,coeff_stretch,
    if_pos (dvd_mul_right _ _),Nat.mul_div_cancel_left _ (by omega)]

theorem scaled_at (d i : ℕ) (hd : 0 < d) :
    coeff (d * (3*(2*i+1)^2)) (cubic d) = (-1:ℤ)^i * (2*i+1) := by
  rw [← tri.eq, mul_add,← mul_assoc, mul_comm d 24,coeff_scaled _ hd, coeff_at]

theorem scaled_off (d m : ℕ) (hd : 0 < d)
    (h : ∀ i, m ≠ d*(3*(2*i+1)^2)) : coeff m (cubic d) = 0 := by
  by_cases hm : d * 3 ≤ m
  · by_cases he : 24*d ∣ m - d*3
    · obtain ⟨n,hn⟩ := he
      have heq : m = d*3+24*d*n := by omega
      rw [heq, coeff_scaled _ hd]
      refine coeff_off _ (fun i hi => h i ?_)
      rw [←tri.eq, heq, hi]; ring
    · have p : stretch (24*d) (by omega) (F 1) = F (24*d) := by
        simpa only [mul_one] using stretch_F (24*d) (by omega) 1 (by decide)
      rw [cubic,mul_pow, ←pow_mul,coeff_X_pow_mul',if_pos hm,
        ←p, ←map_pow, coeff_stretch, if_neg he]
  · rw [cubic,mul_pow, ←pow_mul,coeff_X_pow_mul',if_neg hm]

private lemma residue (k : ℕ) :
    let a := (3*(2*k+1)^2)%7
    (a=0 → k%7=3) ∧ (a=0 ∨ a=3 ∨ a=5 ∨ a=6) := by
  have e : (3*(2*k+1)^2)%7 = (3*(2*(k%7)+1)^2)%7 := by
    simp only [Nat.mul_mod, Nat.add_mod, Nat.pow_mod, Nat.mod_mod]
  dsimp only
  rw [e]
  have hm := Nat.mod_lt k (by decide : 0 < 7)
  generalize k%7 = j at *
  interval_cases j <;> decide

theorem support (m : ℕ) (h : m%7=1 ∨ m%7=2 ∨ m%7=4) :
    coeff m (((X:PS)*F 24)^3) = 0 := by
  have eq : ((X:PS)*F 24)^3 = cubic 1 := by simp [cubic]
  rw [eq]
  refine scaled_off 1 m (by decide) (fun i hi => ?_)
  rw [one_mul] at hi
  have ht := (residue i).2
  omega

theorem zero (m : ℕ) (h : m%7=0) :
    coeff m (((X:PS)*F 24)^3) = -7 * coeff m (((X:PS)^49 * F (24*49))^3) := by
  have eq : ((X:PS)*F 24)^3 = cubic 1 := by simp [cubic]
  rw [eq]
  change coeff m (cubic 1) = -7 * coeff m (cubic 49)
  by_cases hm : ∃ j, m = 49*(3*(2*j+1)^2)
  · obtain ⟨j,hj⟩ := hm
    have ha : m = 1*(3*(2*(7*j+3)+1)^2) := by rw [hj];ring
    rw [ha,scaled_at _ _ (by decide),←ha, hj,scaled_at _ _ (by decide)]
    rw [pow_add,pow_mul,show (-1:ℤ)^7 = -1 by decide]
    push_cast
    ring
  · push Not at hm
    rw [scaled_off _ _ (by decide) hm, mul_zero]
    refine scaled_off _ _ (by decide) (fun i hi => ?_)
    rw [one_mul] at hi
    have hc : i%7 = 3 := (residue i).1 (by omega)
    refine hm (i/7) ?_
    rw [hi, show 2*i+1=7*(2*(i/7)+1) by omega]
    ring

end
end MST87.Jacobi

