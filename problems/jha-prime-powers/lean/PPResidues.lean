import PPBernoulli
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace Four.Tower.PrimePower
open Four.Tower Finset
variable {p : ℕ} [hp : Fact p.Prime]

theorem integral_den {q : ℚ} (h : 0 ≤ padicValRat p q) : ¬ p ∣ q.den := by
  intro hd
  have hn : ¬p ∣ q.num.natAbs := fun ha =>
    hp.out.not_dvd_one (q.reduced ▸ Nat.dvd_gcd ha hd)
  have hv := one_le_padicValNat_of_dvd q.den_ne_zero hd
  rw [padicValRat_def, padicValInt, padicValNat.eq_zero_of_not_dvd hn] at h
  omega

theorem reduce_nonneg {q : ℚ} (hq : 0 ≤ padicValRat p q) :
    Reduced p q (rationalResidue p q) := reduced_rationalResidue hp.out q (integral_den hq)

theorem reduced_mul {q s : ℚ} {x y : R p} (a : Reduced p q x) (b : Reduced p s y) :
    Reduced p (q*s) (x*y) := by
  obtain ⟨n,d,hd,hq,hx⟩ := a
  obtain ⟨m,e,he,hs,hy⟩ := b
  refine ⟨n*m,d*e,fun h => (hp.out.dvd_mul.mp h).elim hd he,?_,?_⟩
  · push_cast
    rw [← hq, ← hs]
    ring
  · push_cast
    rw [hx, hy]
    ring

theorem reduce_order {q : ℚ} {k : ℕ} (hq : q ≠ 0) (hk : (k : ℤ) ≤ padicValRat p q) :
    (p : R p)^k ∣ rationalResidue p q := by
  let t := q / (p:ℚ)^k
  have hpq : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have ht : 0 ≤ padicValRat p t := by
    dsimp [t]
    rw [padicValRat.div hq (pow_ne_zero _ hpq),
      padicValRat.pow hpq, padicValRat.self hp.out.one_lt, mul_one]
    omega
  have hn : Reduced p ((p:ℚ)^k) ((p:R p)^k) := by
    refine ⟨(p:ℤ)^k,1,hp.out.not_dvd_one,?_,?_⟩ <;> push_cast <;> ring
  refine ⟨rationalResidue p t, ?_⟩
  apply Reduced.unique hp.out (reduce_nonneg (by omega))
  convert reduced_mul hn (reduce_nonneg ht) using 1
  dsimp [t]
  field_simp

end Four.Tower.PrimePower
