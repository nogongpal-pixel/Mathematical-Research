import PPCenterCube

namespace Four.Tower.PrimePower.Pfaff
open Finset
variable {p : ℕ}

def pNum {K : Type*} [CommRing K] (b : Bool) (f : ℤ → K) : K :=
  if b then f (-2)^4*f 2^3*f 1*f (-3)*f (-8) else f (-2)^4*f 2^2*f 1*f (-3)*f (-6)
def pDen {K : Type*} [CommRing K] (b : Bool) (f : ℤ → K) : K :=
  if b then f 4*f (-4)^4 else f (-4)^3

def cubic (b : Bool) : ℕ := if b then 118 else 22

def slot (p i : ℕ) : R p := (4:R p)⁻¹*((i+1:ℕ):R p)⁻¹

def halfProd (p n : ℕ) (k : ℤ) : R p :=
  ∏ i ∈ range n, (1+(k:R p)*(p:R p)*slot p i)

theorem p_four_zero (p : ℕ) : (p:R p)^4=0 := by
  rw [←Nat.cast_pow,ZMod.natCast_self]

private theorem factor {K : Type*} [CommRing K] (b : Bool) (t : K) (h : t^4=0) :
    pNum b (fun k => 1+(k:K)*t) = pDen b (fun k => 1+(k:K)*t) *
      (1-11*t^2-(cubic b:K)*t^3) := by
  cases b
  · simp [pNum,pDen,cubic]
    linear_combination (1152*t^5-576*t^4-1376*t^3-400*t^2+632*t-116)*h
  · simp [pNum,pDen,cubic]
    linear_combination (3072*t^6+128*t^5+116416*t^4-78688*t^3+8752*t^2+3608*t-692)*h

private theorem prod_num (b : Bool) (n : ℕ) : pNum b (halfProd p n) =
    ∏ i ∈ range n, pNum b (fun k => 1+(k:R p)*((p:R p)*slot p i)) := by
  cases b <;> simp only [pNum,halfProd,Bool.false_eq_true,↓reduceIte,prod_mul_distrib,Finset.prod_pow, mul_assoc]

private theorem prod_den (b : Bool) (n : ℕ) : pDen b (halfProd p n) =
    ∏ i ∈ range n, pDen b (fun k => 1+(k:R p)*((p:R p)*slot p i)) := by
  cases b <;> simp only [pDen,halfProd,Bool.false_eq_true,↓reduceIte,prod_mul_distrib,Finset.prod_pow, mul_assoc]

private theorem jet_prod (b : Bool) (n : ℕ) :
    (∏ i ∈ range n, (1-11*((p:R p)*slot p i)^2-(cubic b:R p)*((p:R p)*slot p i)^3)) =
      1-11*(p:R p)^2*(∑ i ∈ range n, slot p i^2) -
        (cubic b:R p)*(p:R p)^3*(∑ i ∈ range n, slot p i^3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ,ih,sum_range_succ,sum_range_succ]
    let A := ∑ i ∈ range n,slot p i^2
    let B := ∑ i ∈ range n,slot p i^3
    let x := slot p n
    let k : R p := cubic b
    change (1-11*(p:R p)^2*A-k*(p:R p)^3*B)*(1-11*((p:R p)*x)^2-k*((p:R p)*x)^3)=_
    change _ = 1-11*(p:R p)^2*(A+x^2)-k*(p:R p)^3*(B+x^3)
    linear_combination ((11*A+k*(p:R p)*B)*(11*x^2+k*(p:R p)*x^3))*(p_four_zero p)

theorem closed_product_moment (b : Bool) (n : ℕ) :
    pNum b (halfProd p n)=pDen b (halfProd p n)*
      (1-11*(p:R p)^2*(∑ i ∈ range n,slot p i^2) -
        (cubic b:R p)*(p:R p)^3*(∑ i ∈ range n,slot p i^3)) := by
  rw [prod_num,prod_den,←jet_prod,←prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  apply factor
  rw [mul_pow,p_four_zero,zero_mul]

end Four.Tower.PrimePower.Pfaff
