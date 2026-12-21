import PPInverseSun
import TowerHarmonicField
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Data.Nat.Choose.Lucas

namespace Four.Tower.PrimePower
open Finset Four.Tower.Harmonic
variable {p : ℕ} [hp : Fact p.Prime]

omit hp in
private lemma bin_step (k : ℕ) :
    ((k:R p)+1)*((k+1).centralBinom:R p) =
      (4*(k:R p)+2)*(k.centralBinom:R p) := by
  have h := congrArg (fun b:ℕ => (b:R p)) (Nat.succ_mul_centralBinom_succ k)
  simp only [Nat.cast_succ,Nat.cast_mul] at h
  norm_num only [Nat.cast_zero,zero_add,one_add_one_eq_two] at h
  linear_combination h

omit hp in
private lemma nil_twop : IsNilpotent (2*(p:R p)) :=
  ⟨4,by rw [mul_pow,←Nat.cast_pow,ZMod.natCast_self,mul_zero]⟩

private lemma auto_unit {k : ℕ} (hk : 0 < k) (hlt : k < p) :
    IsUnit (2*(p:R p)-(k:R p)) := by
  rw [sub_eq_add_neg]
  apply nil_twop.isUnit_add_right_of_commute
  · exact (cast_unit hp.out k hk hlt).neg
  · exact Commute.all _ _

private def T (p k : ℕ) : R p := (k:R p)*(k.centralBinom:R p)*((p-k).centralBinom:R p)

private lemma init (h5 : 5<p) : (p:R p)^2 ∣ T p 1+2*(p:R p) := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=2*p) (k:=p)
  have hmod : p.centralBinom ≡ 2 [MOD p] := by
    simpa [Nat.centralBinom,Nat.mul_div_cancel _ hp.out.pos, Nat.div_self hp.out.pos,
      Nat.choose_one_right] using h
  obtain ⟨d,hd⟩ : (p:R p) ∣ (p.centralBinom:R p)-2 := by
    apply dvd_proj.mpr
    rw [map_sub,map_natCast,map_ofNat]
    exact sub_eq_zero.mpr (by exact_mod_cast (ZMod.natCast_eq_natCast_iff ..).mpr hmod)
  have step := bin_step (p:=p) (p-1)
  rw [show p-1+1=p by omega,Nat.cast_sub (by omega : 1≤p),Nat.cast_one,sub_add_cancel] at step
  apply (auto_unit (p:=p) (k:=1) (by decide) (by omega)).dvd_mul_left.mp
  refine ⟨d+4,?_⟩
  norm_num only [T,Nat.cast_one,one_mul,Nat.centralBinom,one_add_one_eq_two,
    Nat.mul_one,Nat.choose_one_right,Nat.cast_ofNat] at *
  linear_combination (norm:=ring_nf) -step+(p:R p)*hd

/-- Unit-binomial reflection product, modulo the square of a prime. -/
theorem reflected_binomial (h5 : 5<p) {k : ℕ} (hk : 0 < k) (hkm : k≤p/2) :
    (p:R p)^2 ∣ (k:R p)*(k.centralBinom:R p)*((p-k).centralBinom:R p)+2*(p:R p) := by
  change (p:R p)^2 ∣ T p k+2*(p:R p)
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hzero : k=0
    · simpa [hzero] using init (p:=p) h5
    obtain ⟨d,hd⟩ := ih (by omega) (by omega)
    let y := p-(k+1)
    have en : y+1 = p-k := by dsimp [y];omega
    have ey : (y:R p)=(p:R p)-k-1 := by
      dsimp [y];rw [Nat.cast_sub (by omega : k+1≤p),Nat.cast_succ];ring
    have Hk := bin_step (p:=p) k
    have Hy := bin_step (p:=p) y
    rw [en,ey] at Hy
    have hA : IsUnit ((k:R p)*(2*(p:R p)-(2*(k:R p)+1))) := by
      apply (cast_unit hp.out k (by omega) (by omega)).mul
      simpa using auto_unit (p:=p) (k:=2*k+1) (by omega) (by omega)
    apply hA.dvd_mul_left.mp
    refine ⟨(2*(k:R p)+1)*((p:R p)-k)*d-2,?_⟩
    dsimp only [T] at hd ⊢
    rw [Nat.cast_succ]
    change _*((((k:R p)+1)*((k+1).centralBinom:R p)*(y.centralBinom:R p))+_)=_
    linear_combination (norm:=ring_nf) (2*(p:R p)-(2*(k:R p)+1))*(k:R p)*(y.centralBinom:R p)*Hk -
      ((2*(k:R p)+1)*(k:R p)*(k.centralBinom:R p))*Hy +
      (2*(k:R p)+1)*((p:R p)-k)*hd

end Four.Tower.PrimePower
