import PPJha46
import PPGlaisher

namespace Four.Tower.PrimePower
open Four.Tower.Harmonic Legendre Finset

variable {p : ℕ} [hp : Fact p.Prime]

private theorem map_inverse {a : R p} (ha : IsUnit a) :
    proj p a⁻¹=(proj p a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [←map_mul,ZMod.mul_inv_of_unit _ ha,map_one]

private theorem pkap {n k : ℕ} (hk : k < p) :
    proj p (kap (qinv p) (n:R p) k) = kap (recip p) (n:ZMod p) k := by
  induction k with
  | zero => simp [kap]
  | succ k ih =>
    have hi : IsUnit ((k:R p)+1) := by simpa using cast_unit hp.out (k+1) (by omega) hk
    simp only [kap,qinv,map_pow,map_mul,map_add,map_sub,map_natCast,map_one,ih (by omega),
      map_inverse hi,recip]

/-- Jha's odd inverse-square weighted central-binomial sum (Lemma 4.6),
with denominators understood in the prime field. -/
theorem jha_odd_square (h5 : 5 < p) :
    2* (∑ i ∈ range (p/2), proj p (cn p (i+1))^2 * odd2 p (i+1) * recip p i)
      = -7*Rat.zmodOf p (_root_.bernoulli (p-3)) := by
  rw [← Legendre.jha_4_6 (p:=p) h5]
  congr 1
  apply sum_congr rfl
  intro i hi
  have hile : i+1 ≤ p/2 := mem_range.mp hi
  have h := dvd_proj.mp (dvd_trans (dvd_pow_self (p:R p) (by decide : 2 ≠ 0))
    (kap_diff hp.out h5 hile))
  rw [map_sub,map_pow,pkap (p:=p) (by omega),sub_eq_zero] at h
  rw [Legendre.evalK,h]

end Four.Tower.PrimePower
