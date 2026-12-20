import Jha.CDefs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Factorial

/-! Reading the coefficient at the first column in the dual numbers. -/
namespace Jha.C
open Finset TrivSqZeroExt
variable {p : ℕ} [Fact p.Prime]

private lemma bfst_nat (n : ℕ) [n.AtLeastTwo] :
    fst (ofNat(n) : A p) = (ofNat(n) : ZMod p) := by
  exact fst_natCast n

private lemma head_rise (w : A p) (j : ℕ) :
    rise w (j+1) = w * rise (w+1) j := by
  unfold rise
  rw [prod_range_succ', mul_comm]
  simp only [Nat.cast_zero, add_zero, Nat.cast_succ]
  congr 1
  refine prod_congr rfl (fun i _ => ?_)
  ring

private lemma pt_rise (j : ℕ) :
    fst (rise (pt p 1) j) = (j.factorial : ZMod p) := by
  induction j with
  | zero => simp [rise]
  | succ j ih =>
    rw [show rise (pt p 1) (j+1) = rise (pt p 1) j * (pt p 1 + j)
        from prod_range_succ (fun i => pt p 1 + i) j,
      fst_mul, ih, Nat.factorial_succ]
    simp [pt]
    ring

/-- An interval of consecutive factors from ε-j to ε+k has a distinguished
    factor ε. Its first-order coefficient is (-1)^j j! k!. -/
private lemma block (j k : ℕ) :
    let b := rise ((DualNumber.eps : A p) - (j : A p)) (j+k+1)
    fst b = 0 ∧ snd b = (-1:ZMod p)^j * (j.factorial : ZMod p) * (k.factorial : ZMod p) := by
  dsimp only
  induction j with
  | zero =>
    simp only [Nat.cast_zero, sub_zero, zero_add, head_rise _ k, fst_mul, DualNumber.fst_eps,
      zero_mul, DualNumber.snd_mul, DualNumber.snd_eps, one_mul, pow_zero, Nat.factorial_zero,
      Nat.cast_one, true_and]
    simpa [pt, add_comm] using (pt_rise (p := p) k)
  | succ j ih =>
    rw [head_rise, show (DualNumber.eps : A p) - ((j+1 : ℕ) : A p) + 1 =
       DualNumber.eps - (j : A p) by push_cast; ring, show j+1+k=j+k+1 by omega]
    simp only [fst_mul, ih.1, mul_zero, DualNumber.snd_mul, ih.2, fst_sub, DualNumber.fst_eps,
      fst_add, fst_one, fst_natCast, Nat.cast_succ, Nat.factorial_succ, Nat.cast_mul, pow_succ, true_and]
    ring

private lemma boundary_value (i : ℕ) :
    g p i 1 =
      ((2*i).factorial : ZMod p) * (3*i+1).factorial *
        (-((i:ZMod p)+1)^3 * (566*((i:ZMod p)+1)^2-445*((i:ZMod p)+1)+89) *
          (((4*(i:ZMod p)+2)^5)⁻¹) *
          ((-1:ZMod p)^i * (i.factorial : ZMod p)^10 * (((2*i).factorial : ZMod p)^5)⁻¹) *
          (((i+1).factorial : ZMod p)^5)⁻¹) := by
  let w := pt p 1
  let b := rise ((DualNumber.eps : A p) - ((2*i : ℕ) : A p)) (2*i+(3*i+1)+1)
  have bh : fst b = 0 ∧ snd b = ((2*i).factorial : ZMod p) * (3*i+1).factorial := by
    simpa [b, pow_mul] using (block (p := p) (2*i) (3*i+1))
  have hb : b = (w-2*(i : A p)-1) * rise (w-2*(i : A p)) (5*i+1) := by
    dsimp only [b, w, pt]
    rw [head_rise, show 2*i+(3*i+1)=5*i+1 by omega]
    push_cast
    rw [show (DualNumber.eps : A p) - 2 * (i:A p) = 1 + DualNumber.eps - 2 * (i:A p) - 1 by ring,
        sub_add_cancel]
  have hG : G i w = b * (-P ((i:A p)+1) (w-1) * (D p i)⁻¹ * coeff p i *
      (rise w (i+1)^5)⁻¹) := by
    rw [hb]
    unfold G U
    ring
  unfold g
  rw [hG, DualNumber.snd_mul, bh.1, bh.2, zero_mul, zero_add]
  simp only [w, fst_mul, fst_inv, fst_pow, pt_rise]
  simp [P, Q, D, coeff, pt, bfst_nat]

private lemma normalize {a b d e : ZMod p} (q s c : ZMod p) (h2 : (2:ZMod p) ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) :
    s*(-1)*q*3*a*c*(a*e)^5 / (a^4*b*(2*a*(b*d))^4) =
    6 * (d * c * (-a^3*q*((2*b)^5)⁻¹ * (s*e^10*(d^5)⁻¹) * ((a*e)^5)⁻¹)) := by
  field_simp
  ring

/-- Boundary derivative after cancellation of the possibly singular 3t−1. -/
theorem boundary {p m i : ℕ} [Fact p.Prime] (hp : 5 < p) (hm : 2*m+1=p) (hi : i < m) :
    (let t := i+1
     (-1:ZMod p)^t * (566*(t:ZMod p)^2-445*t+89) * 3 * t * ((3*t-2).factorial : ZMod p) *
        (t.factorial : ZMod p)^5 / ((t:ZMod p)^4 * (2*t-1) * ((2*t).factorial : ZMod p)^4)) =
    6 * g p i 1 := by
  have prime : Nat.Prime p := Fact.out
  have hn (j : ℕ) (h : 0 < j) (hj : j < p) : (j : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff _ _).mp (Nat.not_dvd_of_pos_of_lt h hj)
  have hf (j : ℕ) (hj : j < p) : (j.factorial : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff _ _).mp (mt prime.dvd_factorial.mp (not_le.mpr hj))
  have h2 : (2:ZMod p) ≠ 0 := by simpa using hn 2 (by decide) (by omega)
  have ha : (i : ZMod p)+1 ≠ 0 := by simpa using hn (i+1) (by omega) (by omega)
  have hb : 2*(i : ZMod p)+1 ≠ 0 := by simpa using hn (2*i+1) (by omega) (by omega)
  dsimp only
  rw [boundary_value, show 3*(i+1)-2=3*i+1 by omega, show 2*(i+1)=2*i+1+1 by omega,
    Nat.factorial_succ (2*i+1), Nat.factorial_succ (2*i), Nat.factorial_succ i,
    pow_succ (-1:ZMod p) i]
  push_cast
  rw [show (2:ZMod p)*i+1+1 = 2*(i+1) by ring,
    show (2:ZMod p)*(i+1)-1 = 2*i+1 by ring,
    show (4:ZMod p)*i+2 = 2*(2*i+1) by ring]
  exact normalize _ _ _ h2 ha hb (hf _ (by omega)) (hf _ (by omega))

end Jha.C
