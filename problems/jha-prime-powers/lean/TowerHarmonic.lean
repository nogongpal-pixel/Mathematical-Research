import Four.TowerExtra
import Mathlib.Data.Nat.Choose.Central

/-! Finite harmonic identity by a telescoping certificate in the two indices. -/
namespace Four.Tower.Harmonic
open Finset
variable {K : Type*} [CommRing K]

/-- The signed product (-1)^i binom(n,i) binom(n+i,i) when q(j)=1/(j+1). -/
def kap (q : ℕ → K) (n : K) : ℕ → K
  | 0 => 1
  | j+1 => kap q n j * (j-n) * (j+1+n) * q j ^ 2

private def mid (q : ℕ → K) (n : K) : ℕ → K
  | 0 => 1
  | j+1 => mid q n j * ((j:K)^2-n^2) * q j ^ 2

private theorem kap_upper (q : ℕ → K) (n : K) (j : ℕ) :
    n * kap q n j = (n+j) * mid q n j := by
  induction j with
  | zero => simp [kap,mid]
  | succ j ih =>
    simp only [kap,mid,Nat.cast_succ]
    linear_combination (j-n)*(j+1+n)*q j^2 * ih

private theorem kap_lower (q : ℕ → K) (n : K) (j : ℕ) :
    n * kap q (n-1) j = (n-j) * mid q n j := by
  induction j with
  | zero => simp [kap,mid]
  | succ j ih =>
    simp only [kap,mid,Nat.cast_succ]
    linear_combination ((j:K)-n+1)*(j+n)*q j^2 * ih

private theorem mid_sum (q : ℕ → K) (n : ℕ)
    (hq : ∀ i < n, ((i:K)+1) * q i = 1) (j : ℕ) (hj : j ≤ n) :
    (n:K)^2 * (∑ i ∈ range j, mid q n i) = -(j:K)^2 * mid q n j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hu := congrArg (fun x : K => x^2) (hq j (by omega))
    simp only [one_pow] at hu
    rw [sum_range_succ,mul_add,ih (by omega),mid,Nat.cast_succ]
    linear_combination mid q n j * ((j:K)^2 - n^2) * hu

/-- Exact harmonic evaluation by finite second-order products. -/
theorem weighted_kap (q : ℕ → K) (n : ℕ)
    (hq : ∀ i < n, ((i:K)+1)*q i = 1) :
    ∑ i ∈ range n, kap q (n:K) (i+1) * q i = -2 * ∑ i ∈ range n, q i := by
  induction n with
  | zero => simp
  | succ n ih =>
    let u : K := n + 1
    have hnu : u * q n = 1 := hq n (by omega)
    have hnat : ((n+1 : ℕ):K) = u := by simp [u]
    have hm := mid_sum q (n+1) hq (n+1) le_rfl
    rw [hnat] at hm
    have hsq := congrArg (fun x : K => x^2) hnu
    simp only [one_pow] at hsq
    have htot : (∑ i ∈ range (n+1), mid q u i) + mid q u (n+1) = 0 := by
      linear_combination (norm := ring_nf) (q n)^2 * hm -
        ((∑ i ∈ range (n+1), mid q u i) + mid q u (n+1)) * hsq
    have htail : ∑ i ∈ range (n+1), mid q u (i+1) = -1 := by
      have h := sum_range_succ' (mid q u) (n+1)
      rw [sum_range_succ (f := mid q u) (n+1)] at h
      simp only [mid] at h
      exact eq_neg_of_add_eq_zero_left (h.symm.trans htot)
    have hdiff (i : ℕ) (hi : i < n+1) :
        u * ((kap q u (i+1) - kap q (n:K) (i+1))*q i) =
        2*mid q u (i+1) := by
      have hl := kap_lower q u (i+1)
      rw [show u-1=(n:K) by dsimp [u]; ring] at hl
      have hh := kap_upper q u (i+1)
      simp only [Nat.cast_succ] at hh hl
      linear_combination q i * hh - q i * hl + 2 * mid q u (i+1) * hq i hi
    have hd := sum_congr rfl (fun i hi => hdiff i (mem_range.mp hi))
    rw [← mul_sum, ← mul_sum, htail] at hd
    simp_rw [sub_mul, sum_sub_distrib] at hd
    have hcut : kap q (n:K) (n+1) = 0 := by simp [kap]
    rw [sum_range_succ (f := fun i => kap q (n:K) (i+1) * q i), hcut,
      zero_mul,add_zero,ih (fun i hi => hq i (by omega))] at hd
    rw [hnat,sum_range_succ (f := q)]
    linear_combination (norm := ring_nf) q n * hd -
      ((∑ i ∈ range (n+1), kap q u (i+1) * q i) + 2*∑ i ∈ range n, q i) * hnu


theorem cast_unit {p : ℕ} (hp : p.Prime) (i : ℕ) (hi : 0 < i) (hi' : i < p) :
    IsUnit (i : R p) :=
  (ZMod.isUnit_iff_coprime i _).mpr ((hp.coprime_iff_not_dvd.mpr (fun hd =>
    hi'.not_ge (Nat.le_of_dvd hi hd))).symm.pow_right 4)

abbrev qinv (p j : ℕ) : R p := ((j:R p)+1)⁻¹

theorem qinv_ok {p : ℕ} (hp : p.Prime) {i : ℕ} (hi : i+1 < p) :
    ((i:R p)+1)*qinv p i=1 := by
  apply ZMod.mul_inv_of_unit
  simpa using cast_unit hp (i+1) (by omega) hi

def cn (p i : ℕ) : R p := (i.centralBinom : R p)*((4:R p)^i)⁻¹

theorem cn_step {p : ℕ} (hp : p.Prime) (h5 : 5 < p) (i : ℕ) (hi : i+1 < p) :
    cn p (i+1) = cn p i * (2*i+1) * qinv p i * (2:R p)⁻¹ := by
  have h₂ : IsUnit (2:R p) := by simpa using cast_unit hp 2 (by omega) (by omega)
  have h₄ : IsUnit (4:R p) := by simpa using cast_unit hp 4 (by omega) (by omega)
  have hB : ((i:R p)+1)*((i+1).centralBinom:R p)=2*(2*(i:R p)+1)*(i.centralBinom:R p) := by
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using congrArg (fun n : ℕ => (n:R p)) (Nat.succ_mul_centralBinom_succ i)
  have hx : ((4:R p)^(i+1))⁻¹ = ((4:R p)^i)⁻¹ * (2:R p)⁻¹ ^2 := by
    apply ZMod.inv_eq_of_mul_eq_one
    rw [pow_succ (4:R p) i]
    calc
      _ = ((4:R p)^i*((4:R p)^i)⁻¹) * ((2:R p)*2⁻¹)^2 := by ring
      _ = 1 := by rw [ZMod.mul_inv_of_unit _ (h₄.pow i), ZMod.mul_inv_of_unit _ h₂]; norm_num
  rw [cn,cn,hx]
  have hm : (2:R p)*2⁻¹=1 := ZMod.mul_inv_of_unit _ h₂
  have hQ := qinv_ok hp hi
  linear_combination (norm := ring_nf)
    ((4:R p)^i)⁻¹ * qinv p i * (2:R p)⁻¹^2 * hB -
    (((i+1).centralBinom:R p) * ((4:R p)^i)⁻¹ * (2:R p)⁻¹^2) * hQ +
    ((i.centralBinom:R p) * ((4:R p)^i)⁻¹ * qinv p i * (2*i+1) * (2:R p)⁻¹) * hm

theorem kap_diff {p : ℕ} (hp : p.Prime) (h5 : 5 < p) {i : ℕ} (hi : i ≤ p/2) :
    (p:R p)^2 ∣ cn p i ^2 - kap (qinv p) ((p/2:ℕ):R p) i := by
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hz : (p:R p)=2*((p/2:ℕ):R p)+1 := by
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using congrArg (fun n : ℕ => (n:R p)) (show p=2*(p/2)+1 by omega)
  have hu : (2:R p)*2⁻¹=1 := ZMod.mul_inv_of_unit _ (by simpa using cast_unit hp 2 (by omega) (by omega))
  induction i with
  | zero => simp [cn,kap]
  | succ i ih =>
    obtain ⟨k,hk⟩ := ih (by omega)
    rw [cn_step hp h5 i (by omega),kap]
    let z := ((i:R p)-(p/2:ℕ))*(i+1+(p/2:ℕ))
    refine ⟨qinv p i^2 * (k*z + cn p i^2*(2:R p)⁻¹^2), ?_⟩
    have hyd : ((2*(i:R p)+1)*2⁻¹)^2-z=(p:R p)^2*2⁻¹^2 := by
      rw [hz]
      dsimp [z]
      linear_combination (norm := ring_nf) (((i:R p)-(p/2:ℕ))*(i+1+(p/2:ℕ))*(2*2⁻¹+1))*hu
    dsimp [z] at hyd ⊢
    linear_combination (norm := ring_nf) (qinv p i)^2*((i:R p)-(p/2:ℕ))*(i+1+(p/2:ℕ))*hk + (qinv p i)^2*(cn p i)^2*hyd

/-- The first harmonic block sum in the ring of the tower, modulo p². -/
theorem weight_zero_half {p : ℕ} (hp : p.Prime) (h5 : 5 < p) :
    (p:R p)^2 ∣ (∑ i ∈ range (p/2), weight₀ p i) + 2*harmonic p (p/2) := by
  have ht := weighted_kap (qinv p) (p/2) (fun _ hi => qinv_ok hp (by omega))
  change _ = -2 * harmonic p (p/2) at ht
  change (p:R p)^2 ∣ (∑ i ∈ range (p/2), cn p (i+1)^2*qinv p i) + _
  rw [show 2*harmonic p (p/2) = -(∑ i ∈ range (p/2), kap (qinv p) (p / 2:ℕ) (i+1)*qinv p i) by rw [ht]; ring,
    ← sub_eq_add_neg,← sum_sub_distrib]
  apply Finset.dvd_sum
  intro i hi
  rw [← sub_mul]
  exact dvd_mul_of_dvd_left (kap_diff hp h5 (by have := mem_range.mp hi; omega)) _

end Four.Tower.Harmonic
