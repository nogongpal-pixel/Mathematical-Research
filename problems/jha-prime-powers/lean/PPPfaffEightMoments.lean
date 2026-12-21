import PPPfaffReduction
import PPPfaffEightCenter

namespace Four.Tower.PrimePower.Pfaff
open Finset
variable {p : ℕ}

def cubic8 (b : Bool) : ℕ := if b then 342 else 438

set_option maxHeartbeats 1500000 in
private theorem factor8 {K : Type*} [CommRing K] (b : Bool) (t : K) (h : t^4=0) :
    q8Num b (fun k => 1+(k:K)*t) = q8Den b (fun k => 1+(k:K)*t) *
      (1-11*t^2-(cubic8 b:K)*t^3) := by
  cases b
  · simp [q8Num,q8Den,cubic8]
    linear_combination (-4436+98536*t^1-800656*t^2+1695008*t^3+16471488*t^4-132178816*t^5+330437888*t^6+346308096*t^7-4311800832*t^8+11580176384*t^9-14519578624*t^10+7347789824*t^11+6176768*t^12-4620288*t^13+1179648*t^14)*h
  · simp [q8Num,q8Den,cubic8]
    linear_combination (-2708+76440*t^1-828464*t^2+3549408*t^3+6825280*t^4-147258496*t^5+651940608*t^6-763567616*t^7-4322104320*t^8+22186035200*t^9-47132971008*t^10+50904932352*t^11-22935453696*t^12-13991936*t^13+3932160*t^14)*h

private theorem prod_num8 (b : Bool) (n : ℕ) : q8Num b (halfProd p n) =
    ∏ i ∈ range n, q8Num b (fun k => 1+(k:R p)*((p:R p)*slot p i)) := by
  cases b <;> simp only [q8Num,halfProd,Bool.false_eq_true,↓reduceIte,prod_mul_distrib,Finset.prod_pow, mul_assoc]

private theorem prod_den8 (b : Bool) (n : ℕ) : q8Den b (halfProd p n) =
    ∏ i ∈ range n, q8Den b (fun k => 1+(k:R p)*((p:R p)*slot p i)) := by
  cases b <;> simp only [q8Den,halfProd,Bool.false_eq_true,↓reduceIte,prod_mul_distrib,Finset.prod_pow, mul_assoc]

private theorem jet_prod8 (b : Bool) (n : ℕ) :
    (∏ i ∈ range n, (1-11*((p:R p)*slot p i)^2-(cubic8 b:R p)*((p:R p)*slot p i)^3)) =
      1-11*(p:R p)^2*(∑ i ∈ range n, slot p i^2) -
        (cubic8 b:R p)*(p:R p)^3*(∑ i ∈ range n, slot p i^3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ,ih,sum_range_succ,sum_range_succ]
    let A := ∑ i ∈ range n,slot p i^2
    let B := ∑ i ∈ range n,slot p i^3
    let x := slot p n
    let k : R p := cubic8 b
    change (1-11*(p:R p)^2*A-k*(p:R p)^3*B)*(1-11*((p:R p)*x)^2-k*((p:R p)*x)^3)=_
    change _ = 1-11*(p:R p)^2*(A+x^2)-k*(p:R p)^3*(B+x^3)
    linear_combination ((11*A+k*(p:R p)*B)*(11*x^2+k*(p:R p)*x^3))*(p_four_zero p)

theorem closed8 (b : Bool) (n : ℕ) :
    q8Num b (halfProd p n)=q8Den b (halfProd p n)*
      (1-11*(p:R p)^2*(∑ i ∈ range n,slot p i^2) -
        (cubic8 b:R p)*(p:R p)^3*(∑ i ∈ range n,slot p i^3)) := by
  rw [prod_num8,prod_den8,←jet_prod8,←prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  apply factor8
  rw [mul_pow,p_four_zero,zero_mul]

variable [hp : Fact p.Prime]

def branch8 (p : ℕ) (b : Bool) : R p :=
  1-11*(p:R p)^2*(∑ i ∈ range (p/2),slot p i^2) -
    (cubic8 b:R p)*(p:R p)^3*(∑ i ∈ range (p/2),slot p i^3)

/-- The linear combination of the two terminating Pfaff evaluations needed
for the VIII bulk, before multiplication by the leading center constant. -/
theorem mean8_bernoulli (h5 : 5 < p) :
    6*(3*branch8 p true-branch8 p false) = 12+91*(p:R p)^3*rationalResidue p (_root_.bernoulli (p-3)) := by
  let B := rationalResidue p (_root_.bernoulli (p-3))
  obtain ⟨u,hu⟩ := (square_bernoulli h5).1
  obtain ⟨v,hv⟩ := cubered h5
  have hA := power_moment h5 2 (p/2)
  have hC := power_moment h5 3 (p/2)
  have h : 16*(6*(3*branch8 p true-branch8 p false)-12-91*(p:R p)^3*B)=0 := by
    dsimp [branch8,cubic8,B]
    linear_combination (norm:=ring_nf) -132*(p:R p)^2*hA-882*(p:R p)^3*hC-
      44*(p:R p)^2*hu-882*(p:R p)^3*hv-(44*u+882*v)*p_four_zero p
  have hu4 : IsUnit (4:R p) := by simpa using Harmonic.cast_unit hp.out 4 (by omega) (by omega)
  have u16 : IsUnit (16:R p) := by convert hu4.pow 2 using 1; norm_num
  have hh := congrArg (fun z : R p => (16:R p)⁻¹*z) h
  dsimp only at hh
  rw [←mul_assoc,ZMod.inv_mul_of_unit _ u16,one_mul,mul_zero] at hh
  change 6*(3*branch8 p true-branch8 p false)=12+91*(p:R p)^3*B
  linear_combination hh

theorem branch8_reduced (b : Bool) (h5 : 5 < p) :
    Reduced p (q8Num b (Centre.Q p) / q8Den b (Centre.Q p)) (branch8 p b) := by
  let D := halfProd p (p/2)
  have hn : Reduced p (q8Num b (Centre.Q p)) (q8Num b D) := by
    cases b <;> simp [q8Num] <;> repeat' first | apply reduced_mul | apply reduction_pow | apply Qred h5
  have hd : Reduced p (q8Den b (Centre.Q p)) (q8Den b D) := by
    cases b <;> simp [q8Den] <;> repeat' first | apply reduced_mul | apply reduction_pow | apply Qred h5
  have du : IsUnit (q8Den b D) := by
    cases b <;> simp [q8Den,D,half_unit]
  have h := reduced_mul hn (Short.red_inv hd du)
  have he : q8Num b D * (q8Den b D)⁻¹ = branch8 p b := by
    have H : q8Num b D = q8Den b D * branch8 p b := closed8 b (p/2)
    rw [H,mul_right_comm,ZMod.mul_inv_of_unit _ du,one_mul]
  rw [he] at h
  simpa only [div_eq_mul_inv] using h

end Four.Tower.PrimePower.Pfaff
