import TowerHarmonic
import Mathlib.Algebra.DualNumber
import Mathlib.Tactic

/-! A finite-difference certificate for the dual Apéry identity (2.7) in Sun's paper. -/
namespace Four.Tower.DualApery
open Finset TrivSqZeroExt
open Four.Tower.Harmonic
variable {K : Type*} [CommRing K]

def prodK (q : ℕ → K) (x : K) : ℕ → K
  | 0 => 1
  | k+1 => prodK q x k * (1-x^2*q k^2)

def sPoly (q : ℕ → K) (x : K) (k : ℕ) := ∑ i ∈ range k, kap q x (i+1)*q i

theorem both (q : ℕ → K) (x : K) (n : ℕ) (hq : ∀ i<n, ((i:K)+1)*q i=1)
    (k : ℕ) (hk : k<n) :
    kap q x (k+1) = -x * (x+(k+1:K)) * q k^2 * prodK q x k ∧
    kap q (x-1) (k+1) = -x * (x-(k+1:K)) * q k^2 * prodK q x k := by
  induction k with
  | zero => simp [kap,prodK]; constructor <;> ring
  | succ k ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    have u := congrArg (fun y:K => y^2) (hq k (by omega))
    simp only [one_pow] at u
    change (kap q x (k+1)*_*_*_=_) ∧ (kap q (x-1) (k+1)*_*_*_=_)
    rw [a,b,prodK]
    simp only [Nat.cast_succ]
    constructor
    · linear_combination (norm := ring_nf) -x*(x+((k:K)+1+1))*q (k+1)^2*prodK q x k*u
    · linear_combination (norm := ring_nf) -x*(x-((k:K)+1+1))*q (k+1)^2*prodK q x k*u

theorem difference (q : ℕ → K) (x : K) (n : ℕ)
    (hq : ∀ i<n, ((i:K)+1)*q i=1) :
    x*(sPoly q x n - sPoly q (x-1) n) = 2*(prodK q x n-1) := by
  induction n with
  | zero => simp [sPoly,prodK]
  | succ n ih =>
    have e := ih (fun i hi => hq i (by omega))
    obtain ⟨a,b⟩ := both q x (n+1) hq n (by omega)
    simp only [sPoly,sum_range_succ,prodK] at *
    rw [a,b]
    linear_combination (norm := ring_nf) e-2*x^2*q n^2*prodK q x n*hq n (by omega)

private theorem contiguous (q : ℕ → K) (x : K) (n : ℕ)
    (hq : ∀ i<n+1, ((i:K)+1)*q i=1) :
    x*(sPoly q x (n+1)-sPoly q (x-1) n)+2 =
    -(x-((n:K)+1))*q n*(2+2*x*q n+x^2*q n^2)*prodK q x n := by
  have d := difference q x (n+1) hq
  have b := (both q x (n+1) hq n (by omega)).2
  rw [show sPoly q (x-1) (n+1) = sPoly q (x-1) n + kap q (x-1) (n+1)*q n by
    simp only [sPoly,sum_range_succ],b,prodK] at d
  linear_combination (norm := ring_nf) d - (2+2*x*q n)*prodK q x n * hq n (by omega)

private def liftq (q : ℕ → K) (j : ℕ) : DualNumber K := TrivSqZeroExt.inl (q j)
private def t (n : ℕ) : DualNumber K := ((n:K),1)
@[simp] private theorem fst_t (n : ℕ) : (t (K:=K) n).fst=(n:K) := rfl
@[simp] private theorem snd_t (n : ℕ) : (t (K:=K) n).snd=(1:K) := rfl
private def L (q : ℕ → K) (n : ℕ) := (sPoly (liftq q) (t n) n).snd

private theorem fst_prodK (q : ℕ → K) (x : DualNumber K) (n : ℕ) :
    (prodK (liftq q) x n).fst = prodK q x.fst n := by
  induction n with
  | zero => simp [prodK]
  | succ n ih => rw [prodK,prodK];simp [ih,liftq]

private theorem step (q : ℕ → K) (n : ℕ)
    (hq : ∀ i<n+1, ((i:K)+1)*q i=1) :
    2*(L q (n+1)-L q n) = q n^2*(4+5*kap q ((n:K)+1) (n+1)) := by
  let u : K := n+1
  have hu : u*q n=1 := hq n (by omega)
  have hd := contiguous (liftq q) (t (K:=K) (n+1)) n (fun i hi => by
    apply TrivSqZeroExt.ext <;> simp [liftq, hq i hi])
  rw [show t (K:=K) (n+1)-1=t n by apply TrivSqZeroExt.ext <;> simp [t]] at hd
  have h0 := congrArg TrivSqZeroExt.fst hd
  have h1 := congrArg TrivSqZeroExt.snd hd
  simp [liftq,sq, fst_prodK, show (2:DualNumber K).fst=(2:K) from rfl,
    show (2:DualNumber K).snd=(0:K) from rfl] at h0 h1
  have he := (both q u (n+1) hq n (by omega)).1
  change kap q u (n+1) = -u*(u+u)*q n^2*prodK q u n at he
  have he' : kap q u (n+1) = -2*prodK q u n := by
    rw [he]
    linear_combination -2*prodK q u n*(u*q n+1)*hu
  rw [he']
  let V := (sPoly (liftq q) (t (K:=K) (n+1)) (n+1)).fst -
    (sPoly (liftq q) (t (K:=K) n) n).fst
  let D := L q (n+1)-L q n
  change u*V+2=0 at h0
  change u*D+V = -(q n*(2+2*u*q n+u*u*(q n*q n))*prodK q u n) at h1
  rw [show 2+2*u*q n+u*u*(q n*q n) = 5 by linear_combination (u*q n+3)*hu] at h1
  change 2*D=_
  linear_combination (norm := ring_nf) 2*q n*h1 - 2*q n^2*h0 - (2*D-2*q n*V)*hu

private theorem fst_kap (q : ℕ → K) (n k : ℕ) :
    (kap (liftq q) (t (K:=K) n) k).fst = kap q (n:K) k := by
  induction k with
  | zero => simp [kap]
  | succ k ih => simp only [kap,fst_mul,fst_sub,fst_add,fst_one,fst_natCast,fst_pow,ih,fst_t,
      liftq,fst_inl]

/-- Reciprocals on the interval from n-k+1 through n+k, in symmetric order. -/
def window (q : ℕ → K) (n k : ℕ) :=
  ∑ j ∈ range k, (q (n-1-j) + q (n+j))

private theorem snd_kap (q : ℕ → K) (n k : ℕ) (hk : k≤n)
    (hq : ∀ i<2*n, ((i:K)+1)*q i=1) :
    (kap (liftq q) (t (K:=K) n) k).snd = kap q (n:K) k * window q n k := by
  induction k with
  | zero => simp [kap,window]
  | succ k ih =>
    have hleft := hq (n-1-k) (by omega)
    have hleft' : ((n:K)-k)*q (n-1-k)=1 := by
      rw [show ((n-1-k:ℕ):K)+1=(n:K)-k by rw [show n-1-k=n-(k+1) by omega,Nat.cast_sub hk,Nat.cast_succ];ring] at hleft
      exact hleft
    have hright : ((k:K)+1+n)*q (n+k)=1 := by
      convert hq (n+k) (by omega) using 1; push_cast; ring
    have hs := ih (by omega)
    change (kap (liftq q) (t (K:=K) n) k * _ * _ * _).snd = kap q (n:K) k * _ * _ * _ * _
    rw [show window q n (k+1)=window q n k+(q (n-1-k)+q (n+k)) by simp only [window,sum_range_succ]]
    simp only [sq,DualNumber.snd_mul,fst_mul,fst_sub,fst_add,fst_one,fst_natCast,
      snd_sub,snd_add,snd_one,snd_natCast,hs,fst_kap,fst_t,snd_t,liftq,fst_inl,snd_inl]
    linear_combination (norm := ring_nf)
      kap q (n:K) k * ((k:K)+1+n) * (q k)^2 * hleft' -
      kap q (n:K) k * ((k:K)-n) * (q k)^2 * hright

private theorem kap_binom (q : ℕ → K) (n k : ℕ) (hk : k≤n)
    (hq : ∀ i<n, ((i:K)+1)*q i=1) :
    kap q (n:K) k = (-1:K)^k*(n.choose k:K)*((n+k).choose k:K) := by
  induction k with
  | zero => simp [kap]
  | succ k ih =>
    have e := congrArg (fun a:ℕ => (a:K)) (Nat.choose_succ_right_eq n k)
    have f := congrArg (fun a:ℕ => (a:K)) (Nat.succ_mul_choose_eq (n+k) k)
    simp only [Nat.cast_mul,Nat.cast_succ,Nat.cast_sub (by omega : k≤n),Nat.cast_add] at e f
    have h := hq k (by omega)
    change ((n:K)+k+1)*((n+k).choose k:K)=((n+k+1).choose (k+1):K)*((k:K)+1) at f
    have hprod := congrArg₂ (fun a b:K => a*b) e f.symm
    rw [kap,ih (by omega),pow_succ,show n+(k+1)=(n+k)+1 by omega]
    linear_combination (norm := ring_nf)
      (-1:K)^k*q k^2*hprod - (-1:K)^k*(n.choose (k+1):K)*((n+k+1).choose (k+1):K) *
        (((k:K)+1)*q k+1)*h

private theorem dual_sum (q : ℕ → K) (n : ℕ) (hq : ∀ i<n, ((i:K)+1)*q i=1) :
    2*L q n = ∑ i∈range n, q i^2*(4+5*((-1:K)^(i+1)*((i+1).centralBinom:K))) := by
  induction n with
  | zero => simp [L,sPoly]
  | succ n ih =>
    have h := step q n hq
    have hc := kap_binom q (n+1) (n+1) le_rfl hq
    rw [Nat.choose_self,Nat.cast_one,mul_one,Nat.cast_succ,
      show n+1+(n+1)=2*(n+1) by omega] at hc
    change kap q ((n:K)+1) (n+1)=(-1:K)^(n+1)*((n+1).centralBinom:K) at hc
    rw [hc] at h
    rw [sum_range_succ, ←ih (fun i hi => hq i (by omega))]
    linear_combination h

/-- Sun's dual Apéry identity (2.7) over every commutative ring in which
the integers through 2n have the indicated inverses. -/
theorem harmonic_binomial_identity (q : ℕ → K) (n : ℕ)
    (hq : ∀ i<2*n, ((i:K)+1)*q i=1) :
    2*(∑ i∈range n, kap q (n:K) (i+1)*window q n (i+1)*q i) =
      ∑ i∈range n, q i^2*(4+5*((-1:K)^(i+1)*((i+1).centralBinom:K))) := by
  rw [← dual_sum q n (fun i hi => hq i (by omega))]
  congr 1
  unfold L sPoly
  rw [snd_sum]
  apply sum_congr rfl
  intro i hi
  simp only [DualNumber.snd_mul,liftq,fst_inl,snd_inl,mul_zero,zero_add]
  exact congrArg (· * q i) (snd_kap q n (i+1) (mem_range.mp hi) hq).symm

private theorem prod_exp (q : ℕ → K) (x : K) (i : ℕ) :
    ∃ a b : K, prodK (liftq q) ((x,1):DualNumber K) i=(1+x^2*a,x*b) := by
  induction i with
  | zero => exact ⟨0,0,by ext <;> simp [prodK]⟩
  | succ i ih =>
    obtain ⟨a,b,h⟩ := ih
    refine ⟨a-q i^2-x^2*a*q i^2,b-2*q i^2-x^2*(2*a+b)*q i^2,?_⟩
    rw [prodK,h]
    apply TrivSqZeroExt.ext <;> simp [liftq,sq] <;> ring

/-- Applying (2.7) with row length n, at the parameter -1+(n+1),
gives the full alternating central-binomial sum to second order. -/
theorem full_alternating (q : ℕ → K) (n : ℕ) (hq : ∀ i<n, ((i:K)+1)*q i=1) :
    ((n:K)+1)^2 ∣
      5*(∑ i∈range n,(-1:K)^(i+1)*((i+1).centralBinom:K)*q i^2) +
      2*(∑ i∈range n,q i^2) + 4*((n:K)+1)*(∑ i∈range n,q i^3) := by
  let x : K := n+1
  let y : DualNumber K := (x,1)
  have hy : y-1=t (K:=K) n := by apply TrivSqZeroExt.ext <;> simp [y,x,t]
  have ht (i : ℕ) (hi : i<n) : x^2 ∣
      (kap (liftq q) (t (K:=K) n) (i+1) * liftq q i).snd -
      (q i^2-2*x*q i^3) := by
    obtain ⟨a,b,h⟩ := prod_exp q x i
    have he := (both (liftq q) y n (fun j hj => by
      apply TrivSqZeroExt.ext <;> simp [liftq,hq j hj]) i hi).2
    rw [hy] at he
    rw [he]
    change prodK (liftq q) y i = _ at h
    rw [h]
    refine ⟨(((i:K)+1)-2*x)*q i^3*a+(((i:K)+1)-x)*q i^3*b,?_⟩
    simp [liftq,y,sq]
    linear_combination (norm := ring_nf) q i^2*hq i hi
  have hs := dvd_sum (s:=range n) (fun i hi => ht i (mem_range.mp hi))
  simp only [sum_sub_distrib,←mul_sum] at hs
  have hL : L q n=∑ i∈range n, (kap (liftq q) (t (K:=K) n) (i+1)*liftq q i).snd := by
    simp only [L,sPoly,snd_sum]
  rw [← hL] at hs
  obtain ⟨z,hz⟩ := hs
  have d := dual_sum q n hq
  have e (i : ℕ) : q i^2*(4+5*((-1:K)^(i+1)*((i+1).centralBinom:K))) =
      4*q i^2 + 5*((-1:K)^(i+1)*((i+1).centralBinom:K)*q i^2) := by ring
  simp_rw [e] at d
  rw [sum_add_distrib,←mul_sum,←mul_sum] at d
  refine ⟨2*z,?_⟩
  change _=x^2*(2*z)
  dsimp only [x] at hz ⊢
  linear_combination (norm := ring_nf) 2*hz-d

end Four.Tower.DualApery
