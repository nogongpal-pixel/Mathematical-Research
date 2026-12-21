import PPGlaisher
import PPDualApery

/-! The full alternating central-binomial congruence from the dual Apéry
identity at row p-1. -/
namespace Four.Tower.DualApery
open Finset Four.Tower.Harmonic Four.Tower.PrimePower
variable {p : ℕ} [hp : Fact p.Prime]

theorem harmonic_moment_sum (k n : ℕ) :
    harmMoment p k n = ∑ i∈range n, qinv p i^k := by
  unfold harmMoment
  apply sum_congr rfl
  intro i hi
  change (((i+1:ℕ):R p)⁻¹)^k = (((i:R p)+1)⁻¹)^k
  rw [Nat.cast_succ]

private theorem full_cube (h5 : 5<p) :
    (p:R p) ∣ ∑ i∈range (p-1), qinv p i^3 := by
  let N := p-1
  let f := fun i => qinv p i^3
  have he (i:ℕ) (hi:i<N) : (p:R p) ∣ f i + f (N-1-i) := by
    let a := qinv p i
    let b := qinv p (N-1-i)
    have ha : ((i:R p)+1)*a=1 := qinv_ok hp.out (by dsimp [N] at hi;omega)
    have hb := qinv_ok (p:=p) hp.out (i:=N-1-i) (by dsimp [N];omega)
    have hnat : (N-1-i)+1 = p-(i+1) := by dsimp [N] at *;omega
    have hcast := congrArg (fun j:ℕ => (j:R p)) hnat
    simp only [Nat.cast_succ,Nat.cast_sub (show i+1≤p by dsimp [N] at hi;omega)] at hcast
    rw [hcast] at hb
    change ((p:R p)-((i:R p)+1))*b=1 at hb
    have hc : a+b=(p:R p)*a*b := by linear_combination (norm := ring_nf) -b*ha - a*hb
    refine ⟨a*b*(a^2-a*b+b^2),?_⟩
    change a^3+b^3=_
    linear_combination (norm := ring_nf) (a^2-a*b+b^2)*hc
  have hs := dvd_sum (s:=range N) (fun i hi => he i (mem_range.mp hi))
  rw [sum_add_distrib,sum_range_reflect,←two_mul] at hs
  obtain ⟨v,hv⟩ := hs
  have h2 : IsUnit (2:R p) := by simpa using cast_unit hp.out 2 (by omega) (by omega)
  have hh := congrArg (fun c:R p => (2:R p)⁻¹*c) hv
  simp only [← mul_assoc,ZMod.inv_mul_of_unit _ h2,one_mul] at hh
  exact ⟨2⁻¹*v,by change (∑ i∈range N, f i)=_;linear_combination (norm:=ring_nf) hh⟩

/-- Equation (2.9) of Sun, with denominators cleared. -/
theorem alternating_full_bernoulli (h5 : 5<p) :
    (p:R p)^2 ∣ 15 * (∑ i∈range (p-1), (-1:R p)^(i+1)*((i+1).centralBinom:R p)*qinv p i^2) +
      4*(p:R p)*rationalResidue p (_root_.bernoulli (p-3)) := by
  have hh := full_alternating (qinv p) (p-1) (fun i hi => qinv_ok hp.out (by omega))
  rw [Nat.cast_sub (show 1≤p by omega),Nat.cast_one,sub_add_cancel] at hh
  obtain ⟨a,ha⟩ := hh
  obtain ⟨b,hb⟩ := (square_bernoulli (p:=p) h5).2
  have hb' : 3*(∑ i∈range (p-1), qinv p i^2)-2*(p:R p)*rationalResidue p (_root_.bernoulli (p-3)) =
      (p:R p)^2*b := by
    simpa only [harmonic_moment_sum] using hb
  obtain ⟨c,hc⟩ := full_cube (p:=p) h5
  refine ⟨3*a-2*b-12*c,?_⟩
  linear_combination (norm := ring_nf) 3*ha-2*hb'-12*(p:R p)*hc

end Four.Tower.DualApery
