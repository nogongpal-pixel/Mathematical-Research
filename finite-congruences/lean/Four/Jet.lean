import Mathlib.Algebra.Algebra.Basic
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Truncated products with rational shifts in a commutative ℚ-algebra. -/
namespace Four.Jet
noncomputable section
variable {R : Type*} [CommRing R] [Algebra ℚ R]

def exp3 (x : R) : R :=
  1 + x + algebraMap ℚ R (1/2) * x^2 + algebraMap ℚ R (1/6) * x^3

def moment (l : List ℚ) (n : ℕ) : ℚ := (l.map fun a => a^n).sum

def prod (l : List ℚ) (z x : R) : R :=
  (l.map fun a => 1-z*exp3 (algebraMap ℚ R a * x)).prod

private def jet (a b c x : R) := 1 + a*x + b*x^2 + c*x^3

omit [Algebra ℚ R] in
private lemma jet_mul (a b c d e f x : R) (hx : x^4=0) :
    jet a b c x * jet d e f x = jet (a+d) (b+e+a*d) (c+f+a*e+b*d) x := by
  unfold jet
  linear_combination (a*f+b*e+c*d+(b*f+c*e)*x+c*f*x^2) * hx

private lemma two_mul_half : (2:R) * algebraMap ℚ R (1/2) = 1 := by
  simpa only [map_mul,map_one,map_ofNat] using congrArg (algebraMap ℚ R) (show (2:ℚ) * (1/2)=1 by norm_num)

private lemma three_mul_sixth : (3:R) * algebraMap ℚ R (1/6) = algebraMap ℚ R (1/2) := by
  simpa only [map_mul,map_one,map_ofNat] using congrArg (algebraMap ℚ R) (show (3:ℚ) * (1/6)=1/2 by norm_num)

/-- Exponential jet in the first three logarithmic derivatives. -/
private def ejet (a b c x : R) :=
  jet a (algebraMap ℚ R (1/2) * (b+a^2))
    (algebraMap ℚ R (1/6) * (c+3*a*b+a^3)) x

private lemma ejet_mul (a b c d e f x : R) (hx : x^4=0) :
    ejet a b c x * ejet d e f x = ejet (a+d) (b+e) (c+f) x := by
  unfold ejet
  rw [jet_mul _ _ _ _ _ _ _ hx]
  congr 1
  · linear_combination -a*d * two_mul_half (R:=R)
  · linear_combination -(a*e+b*d+a^2*d+a*d^2) * three_mul_sixth (R:=R)

private lemma shift (z N x a : R) (h : (1-z)*N=1) :
    1-z*exp3 (a*x) = (1-z) * ejet ((-z*N)*a) ((-z*N^2)*a^2)
        ((-z*(1+z)*N^3)*a^3) x := by
  have h2 : (1-z)^2*N^2=1 := by rw [← mul_pow,h,one_pow]
  have b : (-z*N^2)*a^2 + ((-z*N)*a)^2 = -z*N*a^2 := by
    linear_combination -z*N*a^2*h
  have c : (-z*(1+z)*N^3)*a^3 + 3*((-z*N)*a)*((-z*N^2)*a^2) +
      ((-z*N)*a)^3 = -z*N*a^3 := by
    linear_combination -z*N*a^3*h2
  unfold ejet
  rw [b,c]
  unfold exp3 jet
  linear_combination z * (a*x+algebraMap ℚ R (1/2)*a^2*x^2+
    algebraMap ℚ R (1/6)*a^3*x^3) * h

private lemma ejet_as_exp3 (a b c x : R) (hx : x^4 = 0) :
    ejet a b c x = exp3 (a*x + algebraMap ℚ R (1/2)*b*x^2 + algebraMap ℚ R (1/6)*c*x^3) := by
  let u := algebraMap ℚ R (1/2)
  let v := algebraMap ℚ R (1/6)
  have h2 : 2*u=1 := two_mul_half
  have h3 : 3*v=u := three_mul_sixth
  let y := a*x + u*b*x^2 + v*c*x^3
  have sq : y^2 = a^2*x^2 + a*b*x^3 := by
    unfold y
    linear_combination ((u*b+v*c*x)^2 + 2*a*v*c)*hx + a*b*x^3 * h2
  have cube : y^3 = a^3*x^3 := by
    rw [pow_succ,sq]
    unfold y
    linear_combination (a^2*b + (a^2+a*b*x)*(u*b+v*c*x))*hx
  change ejet a b c x = exp3 y
  unfold ejet jet exp3
  rw [sq,cube]
  change 1 + a*x + u*(b+a^2)*x^2 + v*(c+3*a*b+a^3)*x^3 =
    1+y+u*(a^2*x^2+a*b*x^3)+v*(a^3*x^3)
  unfold y
  linear_combination a*b*x^3 * h3

/-- The exponential law for two elements of the same fourth-power-zero ideal. -/
theorem exp3_mul (a b x : R) (hx : x^4=0) :
    exp3 (a*x) * exp3 (b*x) = exp3 (a*x+b*x) := by
  have t (c : R) : ejet c 0 0 x = exp3 (c*x) := by
    simp only [ejet_as_exp3 c 0 0 x hx,mul_zero,zero_mul,add_zero]
  rw [← t,← t,ejet_mul _ _ _ _ _ _ _ hx,zero_add,t,add_mul]

/-- Single normalized factor, written as the exponential of its logarithmic jet. -/
theorem exp3_factor (z N y : R) (h : (1-z)*N=1) (hy : y^4=0) :
    (1-z*exp3 y)*N = exp3 ((-z*N)*y + algebraMap ℚ R (1/2)*(-z*N^2)*y^2 +
      algebraMap ℚ R (1/6)*(-z*(1+z)*N^3)*y^3) := by
  have u := shift z N y 1 h
  simp only [one_mul,one_pow,mul_one] at u
  rw [u,mul_right_comm,h,one_mul,ejet_as_exp3 _ _ _ _ hy]

private lemma expansion (l : List ℚ) (z N x : R) (h : (1-z)*N=1) (hx : x^4=0) :
    prod l z x = (1-z)^l.length *
    ejet ((-z*N)*algebraMap ℚ R l.sum)
      ((-z*N^2)*algebraMap ℚ R (moment l 2))
      ((-z*(1+z)*N^3)*algebraMap ℚ R (moment l 3)) x := by
  induction l with
  | nil => simp [prod, moment, ejet, jet]
  | cons a l ih =>
    have h2 : moment (a::l) 2 = a^2 + moment l 2 := by simp [moment]
    have h3 : moment (a::l) 3 = a^3 + moment l 3 := by simp [moment]
    have hc : prod (a::l) z x = (1-z*exp3 (algebraMap ℚ R a*x))*prod l z x := by
      simp [prod]
    rw [hc,shift z N _ _ h, ih, mul_mul_mul_comm, ejet_mul _ _ _ _ _ _ _ hx,
      h2, h3, List.sum_cons, List.length_cons, pow_succ' (1-z) l.length]
    simp only [map_add, map_pow, mul_add]

/-- A list of shifts with zero sum has no linear term in its expansion. -/
theorem prod_eq (l : List ℚ) (z N x : R) (h : (1-z)*N=1) (hx : x^4=0)
    (hl : l.sum=0) :
    prod l z x = (1-z)^l.length * (1 + algebraMap ℚ R (moment l 2 / 2)*x^2*(-z*N^2) +
      algebraMap ℚ R (moment l 3 / 6)*x^3*(-z*(1+z)*N^3)) := by
  rw [expansion l z N x h hx, hl, map_zero, mul_zero]
  have d (a b : ℚ) : algebraMap ℚ R (a/b) = algebraMap ℚ R a * algebraMap ℚ R (1/b) := by
    rw [← map_mul,one_div,div_eq_mul_inv]
  rw [d,d (moment l 3)]
  unfold ejet jet
  ring

/-- A multiplicative inverse of the product with negated shifts. -/
theorem prod_inv (l : List ℚ) (z N x : R) (h : (1-z)*N=1) (hx : x^4=0)
    (hl : l.sum=0) :
    prod l z (-x) * (N^l.length * (1 - algebraMap ℚ R (moment l 2 / 2)*x^2*(-z*N^2) +
      algebraMap ℚ R (moment l 3 / 6)*x^3*(-z*(1+z)*N^3))) = 1 := by
  rw [prod_eq l z N (-x) h (by rw [show (-x)^4=x^4 by ring,hx]) hl, mul_mul_mul_comm,
      ← mul_pow,h,one_pow,one_mul]
  have t (a b c d : R) :
      (1 + a*(-x)^2*b + c*(-x)^3*d) * (1 - a*x^2*b + c*x^3*d) = 1 := by
    linear_combination -(a*b-c*d*x)^2 * hx
  exact t _ _ _ _

end
end Four.Jet
