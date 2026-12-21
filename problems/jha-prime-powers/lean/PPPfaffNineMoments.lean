import PPPfaffReduction
import PPPfaffNineCenter

namespace Four.Tower.PrimePower.Pfaff
open Finset
variable {p : ℕ}

def cubic9 (b : Bool) : ℕ := if b then 164 else 324

set_option maxHeartbeats 1500000 in
private theorem factor9 {K : Type*} [CommRing K] (b : Bool) (t : K) (h : t^4=0) :
    q9Num b (fun k => 1+(k:K)*t) = q9Den b (fun k => 1+(k:K)*t) *
      (1-22*t^2-(cubic9 b:K)*t^3) := by
  cases b
  · simp [q9Num,q9Den,cubic9]
    linear_combination (-1779+18186*t^1+15712*t^2-915072*t^3+4697504*t^4-9982912*t^5+8047104*t^6-183296*t^7-34560*t^8+115200*t^9)*h
  · simp [q9Num,q9Den,cubic9]
    linear_combination (-819+15740*t^1-103384*t^2+153616*t^3+1316416*t^4-7210816*t^5+14249856*t^6-10461440*t^7+274176*t^8-276480*t^9)*h

private theorem prod_num9 (b : Bool) (n : ℕ) : q9Num b (halfProd p n) =
    ∏ i ∈ range n, q9Num b (fun k => 1+(k:R p)*((p:R p)*slot p i)) := by
  cases b <;> simp only [q9Num,halfProd,Bool.false_eq_true,↓reduceIte,prod_mul_distrib,Finset.prod_pow, mul_assoc]

private theorem prod_den9 (b : Bool) (n : ℕ) : q9Den b (halfProd p n) =
    ∏ i ∈ range n, q9Den b (fun k => 1+(k:R p)*((p:R p)*slot p i)) := by
  cases b <;> simp only [q9Den,halfProd,Bool.false_eq_true,↓reduceIte,prod_mul_distrib,Finset.prod_pow, mul_assoc]

private theorem jet_prod9 (b : Bool) (n : ℕ) :
    (∏ i ∈ range n, (1-22*((p:R p)*slot p i)^2-(cubic9 b:R p)*((p:R p)*slot p i)^3)) =
      1-22*(p:R p)^2*(∑ i ∈ range n, slot p i^2) -
        (cubic9 b:R p)*(p:R p)^3*(∑ i ∈ range n, slot p i^3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ,ih,sum_range_succ,sum_range_succ]
    let A := ∑ i ∈ range n,slot p i^2
    let B := ∑ i ∈ range n,slot p i^3
    let x := slot p n
    let k : R p := cubic9 b
    change (1-22*(p:R p)^2*A-k*(p:R p)^3*B)*(1-22*((p:R p)*x)^2-k*((p:R p)*x)^3)=_
    change _ = 1-22*(p:R p)^2*(A+x^2)-k*(p:R p)^3*(B+x^3)
    linear_combination ((22*A+k*(p:R p)*B)*(22*x^2+k*(p:R p)*x^3))*(p_four_zero p)

theorem closed9 (b : Bool) (n : ℕ) :
    q9Num b (halfProd p n)=q9Den b (halfProd p n)*
      (1-22*(p:R p)^2*(∑ i ∈ range n,slot p i^2) -
        (cubic9 b:R p)*(p:R p)^3*(∑ i ∈ range n,slot p i^3)) := by
  rw [prod_num9,prod_den9,←jet_prod9,←prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  apply factor9
  rw [mul_pow,p_four_zero,zero_mul]

variable [hp : Fact p.Prime]

def branch9 (p : ℕ) (b : Bool) : R p :=
  1-22*(p:R p)^2*(∑ i ∈ range (p/2),slot p i^2) -
    (cubic9 b:R p)*(p:R p)^3*(∑ i ∈ range (p/2),slot p i^3)

/-- The linear combination of the two terminating Pfaff evaluations needed
for the IX bulk, before multiplication by the leading center constant. -/
theorem mean9_bernoulli (h5 : 5 < p) :
    6*(3*branch9 p true-branch9 p false) = 12-7*(p:R p)^3*rationalResidue p (_root_.bernoulli (p-3)) := by
  let B := rationalResidue p (_root_.bernoulli (p-3))
  obtain ⟨u,hu⟩ := (square_bernoulli h5).1
  obtain ⟨v,hv⟩ := cubered h5
  have hA := power_moment h5 2 (p/2)
  have hC := power_moment h5 3 (p/2)
  have h : 16*(6*(3*branch9 p true-branch9 p false)-12+7*(p:R p)^3*B)=0 := by
    dsimp [branch9,cubic9,B]
    linear_combination (norm:=ring_nf) -264*(p:R p)^2*hA-252*(p:R p)^3*hC-
      88*(p:R p)^2*hu-252*(p:R p)^3*hv-(88*u+252*v)*p_four_zero p
  have hu4 : IsUnit (4:R p) := by simpa using Harmonic.cast_unit hp.out 4 (by omega) (by omega)
  have u16 : IsUnit (16:R p) := by convert hu4.pow 2 using 1; norm_num
  have hh := congrArg (fun z : R p => (16:R p)⁻¹*z) h
  dsimp only at hh
  rw [←mul_assoc,ZMod.inv_mul_of_unit _ u16,one_mul,mul_zero] at hh
  change 6*(3*branch9 p true-branch9 p false)=12-7*(p:R p)^3*B
  linear_combination hh

theorem branch9_reduced (b : Bool) (h5 : 5 < p) :
    Reduced p (q9Num b (Centre.Q p) / q9Den b (Centre.Q p)) (branch9 p b) := by
  let D := halfProd p (p/2)
  have hn : Reduced p (q9Num b (Centre.Q p)) (q9Num b D) := by
    cases b <;> simp [q9Num] <;> repeat' first | apply reduced_mul | apply reduction_pow | apply Qred h5
  have hd : Reduced p (q9Den b (Centre.Q p)) (q9Den b D) := by
    cases b <;> simp [q9Den] <;> repeat' first | apply reduced_mul | apply reduction_pow | apply Qred h5
  have du : IsUnit (q9Den b D) := by
    cases b <;> simp [q9Den,D,half_unit]
  have h := reduced_mul hn (Short.red_inv hd du)
  have he : q9Num b D * (q9Den b D)⁻¹ = branch9 p b := by
    have H : q9Num b D = q9Den b D * branch9 p b := closed9 b (p/2)
    rw [H,mul_right_comm,ZMod.mul_inv_of_unit _ du,one_mul]
  rw [he] at h
  simpa only [div_eq_mul_inv] using h

end Four.Tower.PrimePower.Pfaff
