import PPTauraso

namespace Four.Tower.DualApery
open Finset Four.Tower.Harmonic Four.Tower.PrimePower
variable {p : ℕ} [hp : Fact p.Prime]

private theorem center_derivative (h5 : 5<p) {k : ℕ} (hk : k≤p/2) :
    (p:R p)^4 ∣ 4*(cn p k^2-kap (qinv p) ((p/2:ℕ):R p) k) +
      (p:R p)*kap (qinv p) ((p/2:ℕ):R p) k*window (qinv p) (p/2) k := by
  let m := p/2
  have ho := Nat.odd_iff.mp (hp.out.odd_of_ne_two (by omega))
  have hm : (p:R p)=2*(m:R p)+1 := by
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using congrArg (fun a:ℕ => (a:R p))
      (show p=2*m+1 by dsimp [m];omega)
  have htwo : (2:R p)*2⁻¹=1 := ZMod.mul_inv_of_unit _ (by simpa using cast_unit hp.out 2 (by omega) (by omega))
  induction k with
  | zero => simp [cn,kap,window]
  | succ k ih =>
    obtain ⟨v,hv⟩ := ih (by omega)
    obtain ⟨w,hw⟩ := kap_diff hp.out h5 (i:=k) (by omega)
    let c := qinv p k
    let d : R p := ((k:R p)-(m:R p))*((k:R p)+1+(m:R p))
    let u := qinv p (m-1-k)
    let v' := qinv p (m+k)
    have hu : ((m:R p)-k)*u=1 := by
      have ha := qinv_ok hp.out (i:=m-1-k) (by dsimp [m];omega)
      rw [show ((m-1-k:ℕ):R p)+1=(m:R p)-k by
        rw [show m-1-k=m-(k+1) by dsimp [m];omega,Nat.cast_sub (show k+1≤m by exact hk),Nat.cast_succ];ring] at ha
      exact ha
    have hv' : ((k:R p)+1+(m:R p))*v'=1 := by
      have ha := qinv_ok hp.out (i:=m+k) (by dsimp [m];omega)
      rw [Nat.cast_add] at ha
      convert ha using 1 <;> ring
    have hd : d*(u+v') = -(p:R p) := by
      dsimp only [d]
      rw [hm]
      linear_combination (norm := ring_nf) -((k:R p)+1+(m:R p))*hu + ((k:R p)-(m:R p))*hv'
    have hf : 4*(((2*(k:R p)+1)*2⁻¹)^2-d)=(p:R p)^2 := by
      rw [hm]
      dsimp only [d]
      linear_combination (norm := ring_nf) (2*(k:R p)+1)^2*(2*2⁻¹+1)*htwo
    let K := kap (qinv p) (m:R p) k
    let B := cn p k^2
    let W := window (qinv p) m k
    change 4*(B-K)+(p:R p)*K*W=(p:R p)^4*v at hv
    change B-K=(p:R p)^2*w at hw
    have hstep : kap (qinv p) (m:R p) (k+1) = K*d*c^2 := by
      dsimp [K,d,c];rw [kap];ring
    have hwstep : window (qinv p) m (k+1) = W+(u+v') := by
      simp only [W,u,v',window,sum_range_succ]
    have hcn : cn p (k+1)^2=B*c^2*(((2*(k:R p)+1)*2⁻¹)^2) := by
      rw [cn_step hp.out h5 k (by omega)];dsimp [B,c];ring
    change (p:R p)^4 ∣ 4*(cn p (k+1)^2-kap (qinv p) (m:R p) (k+1)) +
      (p:R p)*kap (qinv p) (m:R p) (k+1)*window (qinv p) m (k+1)
    rw [hcn,hstep,hwstep]
    refine ⟨c^2*(d*v+w),?_⟩
    linear_combination (norm := ring_nf) c^2*d*hv+B*c^2*hf+(p:R p)*K*c^2*hd+
      (p:R p)^2*c^2*hw

/-- Equation (2.10) of Sun in a form with integer coefficients. -/
theorem alternating_half (h5 : 5<p) :
    (p:R p)^3 ∣ 24*((∑ i∈range (p/2), weight₀ p i)+2*harmonic p (p/2)) +
      15*(p:R p)*(∑ i∈range (p/2),(-1:R p)^(i+1)*((i+1).centralBinom:R p)*qinv p i^2) +
      28*(p:R p)^2*rationalResidue p (_root_.bernoulli (p-3)) := by
  let m := p/2
  let K := fun i => kap (qinv p) (m:R p) (i+1)
  let W := fun i => window (qinv p) m (i+1)
  have hsum : (p:R p)^4 ∣ ∑ i∈range m, (4*(weight₀ p i-K i*qinv p i) +
      (p:R p)*(K i*W i*qinv p i)) := by
    apply dvd_sum
    intro i hi
    have he := dvd_mul_of_dvd_left (center_derivative (p:=p) h5 (k:=i+1) (mem_range.mp hi)) (qinv p i)
    convert he using 1
    change 4*(cn p (i+1)^2*qinv p i-K i*qinv p i)+_=(4*(cn p (i+1)^2-K i)+_)*qinv p i
    dsimp only [K,W,m];ring
  simp only [sum_add_distrib,←mul_sum,sum_sub_distrib] at hsum
  have hk := weighted_kap (qinv p) m (fun i hi => qinv_ok hp.out (by dsimp [m] at hi;omega))
  change (∑ i∈range m, K i*qinv p i) = -2*harmonic p m at hk
  rw [hk] at hsum
  have hd := harmonic_binomial_identity (qinv p) m (fun i hi => qinv_ok hp.out (by dsimp [m] at hi;have := hp.out.odd_of_ne_two (by omega);rw [Nat.odd_iff] at this;omega))
  change 2*(∑ i∈range m, K i*W i*qinv p i) = _ at hd
  have hterm (i:ℕ) : qinv p i^2*(4+5*((-1:R p)^(i+1)*((i+1).centralBinom:R p))) =
      4*qinv p i^2 + 5*((-1:R p)^(i+1)*((i+1).centralBinom:R p)*qinv p i^2) := by ring
  simp_rw [hterm] at hd
  rw [sum_add_distrib,←mul_sum,←mul_sum] at hd
  obtain ⟨a,ha⟩ := hsum
  obtain ⟨b,hb⟩ := (square_bernoulli (p:=p) h5).1
  have hb' : 3*(∑ i∈range m,qinv p i^2)-7*(p:R p)*rationalResidue p (_root_.bernoulli (p-3))=(p:R p)^2*b := by
    simpa only [harmonic_moment_sum] using hb
  refine ⟨6*(p:R p)*a-4*b,?_⟩
  dsimp only [m] at ha hd hb'
  linear_combination (norm := ring_nf) 6*ha-3*(p:R p)*hd-4*(p:R p)*hb'

end Four.Tower.DualApery
