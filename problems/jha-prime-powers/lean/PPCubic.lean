import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.Algebra.Polynomial.Roots
import PPBernoulli
import PPWolstenholme

namespace Four.Tower.PrimePower.Cubic
open Finset Polynomial
noncomputable section

private def twice (n : ℕ) : ℚ[X] :=
  C (2:ℚ)^n * ((Polynomial.bernoulli n).comp (Polynomial.X*C (1/2)) +
    (Polynomial.bernoulli n).comp ((Polynomial.X+1)*C (1/2))) - 2*Polynomial.bernoulli n

private theorem tev (n : ℕ) (x : ℚ) : (twice n).eval x =
    2^n * ((Polynomial.bernoulli n).eval (x/2) +
    (Polynomial.bernoulli n).eval ((x+1)/2)) - 2*(Polynomial.bernoulli n).eval x := by
  simp [twice,eval_comp,div_eq_mul_inv]
  rw [mul_comm]

private theorem constant (n : ℕ) : twice (n+1) = C ((twice (n+1)).eval 0) := by
  apply Polynomial.eq_of_infinite_eval_eq
  have hs : Set.Infinite (Set.range (fun i : ℕ => (i:ℚ))) :=
    Set.infinite_range_of_injective Nat.cast_injective
  apply hs.mono
  rintro _ ⟨i,rfl⟩
  change (twice (n+1)).eval (i:ℚ) = (C _).eval _
  rw [eval_C]
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← ih, Nat.cast_succ,tev,tev]
    rw [show ((i:ℚ)+1+1)/2=1+i/2 by ring,
      Polynomial.bernoulli_eval_one_add,show (i:ℚ)+1=1+i by ring,
      Polynomial.bernoulli_eval_one_add]
    simp only [Nat.add_sub_cancel,Nat.cast_succ,div_pow,pow_succ (2:ℚ) n]
    field_simp
    ring

/-- The Bernoulli polynomial at one half, with denominators cleared. -/
theorem bernoulli_half (n : ℕ) :
    (2:ℚ)^n * (Polynomial.bernoulli n).eval (1/2) = (2-2^n)*_root_.bernoulli n := by
  have h := congrArg (fun f : ℚ[X] => f.derivative.eval 0) (constant n)
  simp only [twice, derivative_sub, derivative_mul, derivative_pow, derivative_C,
      derivative_add, derivative_comp, derivative_X, derivative_one, zero_mul,
      mul_zero,add_zero,zero_add,one_mul,derivative_ofNat,derivative_bernoulli_add_one,
      eval_C,eval_zero,eval_sub,eval_add,eval_mul,eval_pow,eval_comp,eval_X,eval_one,
      eval_natCast,eval_ofNat,bernoulli_eval_zero] at h
  have hn : ((n:ℚ)+1)≠0 := by positivity
  apply mul_left_cancel₀ hn
  rw [pow_succ] at h
  linear_combination h


variable {p : ℕ} [hp : Fact p.Prime]

private theorem bInt {n : ℕ} (hn : n+1 < p) : Rat.IsModIntegral p (_root_.bernoulli n) :=
  (hp.out.coprime_iff_not_dvd.mpr (bernoulli_den_unit hp.out hn)).symm

private theorem mulmod {x y : ℚ} (hx : Rat.IsModIntegral p x) (hy : Rat.IsModIntegral p y) :
    Rat.zmodOf p (x*y) = Rat.zmodOf p x * Rat.zmodOf p y := by
  have he : x*y = ((x.num*y.num:ℤ):ℚ)/((x.den*y.den:ℕ):ℚ) := by
    simp only [Int.cast_mul,Nat.cast_mul,mul_div_mul_comm,Rat.num_div_den]
  rw [Rat.zmodOf_eq_intCast_mul_inv_of_eq_div (mul_ne_zero x.den_ne_zero y.den_ne_zero) (hx.mul_left hy) he,
    Rat.zmodOf_def,Rat.zmodOf_def,Int.cast_mul,Nat.cast_mul,mul_inv_rev]
  ring

private theorem evalmod {n : ℕ} (hn : n+1 < p) {x y : ℚ} (hx : Rat.IsModIntegral p x)
    (h : Rat.QModEq p x y) : Rat.QModEq p ((Polynomial.bernoulli n).eval x)
      ((Polynomial.bernoulli n).eval y) := by
  simp only [Polynomial.bernoulli,eval_finset_sum,eval_monomial]
  apply Rat.QModEq.sum
  intro i hi
  exact (Rat.QModEq.pow hx h _).mul_left ((bInt (by have := mem_range.mp hi;omega)).mul
    (Rat.isModIntegral_natCast p _))

private theorem endpoint (h5 : 5 < p) :
    Rat.QModEq p ((p/2+1:ℕ):ℚ) (1/2) := by
  have hi : (2:ℕ).Coprime p :=
    (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm
  have hh : Rat.IsModIntegral p (1/2:ℚ) := by
    simpa using (Rat.isModIntegral_one p).div_natCast (b:=2) (by decide) hi
  apply (Rat.qModEq_iff_zmodOf_eq (Rat.isModIntegral_natCast _ _) hh).mpr
  rw [Rat.zmodOf_natCast,one_div,show (2:ℚ)=((2:ℕ):ℚ) by norm_num,Rat.zmodOf_natCast_inv (by decide) hi]
  have h2 : (2:ZMod p)≠0 := by simpa using
    (mt (ZMod.natCast_eq_zero_iff 2 p).mp (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2<p)))
  have hodd := Nat.odd_iff.mp (hp.out.odd_of_ne_two (by omega))
  have h := congrArg (fun n : ℕ => (n:ZMod p)) (show (p/2+1)*2=p+1 by omega)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,ZMod.natCast_self,zero_add] at h
  push_cast
  apply eq_inv_of_mul_eq_one_left
  exact h

/-- Cubic harmonic sum in the lower half of the prime field. -/
theorem half_cubic_bernoulli (h5 : 5 < p) :
    ∑ i ∈ range (p/2), ((i:ZMod p)+1)⁻¹^3 =
      -2*Rat.zmodOf p (_root_.bernoulli (p-3)) := by
  let k := p-4
  let n := p-3
  let m := p/2+1
  let S := ∑ i ∈ range m, i^k
  let B := _root_.bernoulli n
  have hn : n=k+1 := by dsimp [n,k];omega
  have hB : Rat.IsModIntegral p B := bInt (by dsimp [n];omega)
  have h := evalmod (n:=n) (by dsimp [n];omega) (Rat.isModIntegral_natCast p m) (endpoint h5)
  have hfa : (n:ℚ)*(S:ℚ) + B = (Polynomial.bernoulli n).eval (m:ℚ) := by
    dsimp [S,B]
    rw [hn]
    push_cast
    linarith [Polynomial.sum_range_pow_eq_bernoulli_sub m k]
  rw [← hfa] at h
  have h' := h.sub (Rat.QModEq.refl p B)
  have h'' := h'.mul_left ((Rat.isModIntegral_natCast p 2).pow n)
  let z : ℤ := 2-2*2^n
  have he : Rat.QModEq p (((2^n*n*S:ℕ):ℚ)) ((z:ℚ)*B) := by
    convert h'' using 1
    · push_cast;ring
    · dsimp [z,B];push_cast
      linear_combination -(bernoulli_half n)
  have hz := (Rat.qModEq_iff_zmodOf_eq (Rat.isModIntegral_natCast p _) ((Rat.isModIntegral_intCast p z).mul hB)).mp he
  rw [Rat.zmodOf_natCast,mulmod (Rat.isModIntegral_intCast p z) hB,Rat.zmodOf_intCast] at hz
  dsimp [z] at hz
  push_cast at hz
  have h₂ : (2:ZMod p)≠0 := by simpa using
    (mt (ZMod.natCast_eq_zero_iff 2 p).mp (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2<p)))
  have h₃ : (3:ZMod p)≠0 := by simpa using
    (mt (ZMod.natCast_eq_zero_iff 3 p).mp (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 3<p)))
  have h2n : (2:ZMod p)^n*4=1 := by
    rw [show (4:ZMod p)=2^2 by norm_num,← pow_add,show n+2=p-1 by dsimp [n];omega]
    exact ZMod.pow_card_sub_one_eq_one h₂
  have hn3 : (n:ZMod p)=-3 := by
    dsimp [n]
    push_cast [Nat.cast_sub (by omega : 3≤p)]
    rw [ZMod.natCast_self];ring
  rw [hn3] at hz
  have hs : (S:ZMod p) = -2*Rat.zmodOf p B := by
    apply mul_left_cancel₀ h₃
    linear_combination (norm := ring_nf) -4*hz -
      (3*(S:ZMod p) - 2*Rat.zmodOf p B)*h2n
  rw [← hs]
  dsimp [S,m]
  push_cast
  rw [sum_range_succ' (f := fun i : ℕ => (i:ZMod p)^k),Nat.cast_zero,zero_pow (by dsimp [k];omega : k≠0),add_zero]
  apply sum_congr rfl
  intro i hi
  have hodd := Nat.odd_iff.mp (hp.out.odd_of_ne_two (by omega))
  have hI : (i:ZMod p)+1≠0 := by
    rw [← Nat.cast_add_one]
    exact mt (ZMod.natCast_eq_zero_iff _ _).mp (Nat.not_dvd_of_pos_of_lt (by omega) (by have :=mem_range.mp hi;omega))
  push_cast
  have hpw := ZMod.pow_card_sub_one_eq_one hI
  rw [show p-1 = k+3 by dsimp [k];omega,pow_add] at hpw
  rw [inv_pow]
  exact (eq_inv_of_mul_eq_one_left hpw).symm

end
end Four.Tower.PrimePower.Cubic
