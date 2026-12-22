import Four.GSLift
import Four.GSLocal
/-! Signed powers and all factors in the unshifted products. -/
namespace Four.GS
open Finset Reflection

variable {S E : Type} [CommRing S] [Field E]
variable {n d D M m l : ℕ} {r : ℤ} {ζ : E}

lemma unit_zpow (f : S →+* E) {t : S} (ht : IsUnit t) (z : ℤ) :
    f (↑(ht.unit ^ z) : S) = f t ^ z := by
  simpa only [Units.val_zpow_eq_zpow_val, Units.coe_map, ht.unit_spec] using
    congrArg Units.val (map_zpow (Units.map f.toMonoidHom) ht.unit z)

lemma residue_A (a : Params d n D M m l r) (h : IsPrimitiveRoot ζ n) :
    ζ ^ r = ((ζ^d)^M)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  have hz : ζ ≠ 0 := h.ne_zero (Nat.ne_of_gt (lt_trans Nat.zero_lt_one a.hn))
  rw [← pow_mul, ← zpow_natCast ζ (d*M), ← zpow_add₀ hz, Nat.cast_mul, a.stop,
    mul_comm, ← Nat.cast_mul, zpow_natCast, pow_mul, h.pow_eq_one, one_pow]

lemma upper_ne (a : Params d n D M m l r) (h : IsPrimitiveRoot ζ n)
    (j : ℕ) (hj : j < M) : 1 - ζ^r * (ζ^d)^j ≠ 0 := by
  have hp := h.pow_of_coprime d a.dn
  rw [residue_A a h, sub_ne_zero, ne_comm, Ne, inv_mul_eq_one₀
    (pow_ne_zero _ (hp.ne_zero (Nat.ne_of_gt (lt_trans Nat.zero_lt_one a.hn))))]
  exact fun e => (ne_of_gt hj) (hp.pow_inj a.small (lt_trans hj a.small) e)

lemma lower_den (ρ : S →+* E) (hs : ∀ t : S, ρ t ≠ 0 → IsUnit t)
    {t : S} (hp : IsPrimitiveRoot (ρ t ^ d) n) :
    ∃ B : ℕ → S, ∀ j : ℕ, j+1 < n → (1-(t^d)^(j+1))*B j = 1 := by
  refine ⟨fun j => Ring.inverse (1-(t^d)^(j+1)), fun j hj =>
    Ring.mul_inverse_cancel _ (hs _ ?_)⟩
  simpa only [map_sub, map_pow, map_one] using
    sub_ne_zero.mpr (hp.pow_ne_one_of_pos_of_lt (Nat.succ_ne_zero j) hj).symm

lemma upper_den (ρ : S →+* E) (hs : ∀ t : S, ρ t ≠ 0 → IsUnit t)
    {t A : S} (a : Params d n D M m l r) (h : IsPrimitiveRoot (ρ t) n)
    (hA : ρ A = ρ t ^ r) :
    ∃ N : ℕ → S, ∀ j < M, (1-A*(t^d)^j)*N j = 1 := by
  refine ⟨fun j => Ring.inverse (1-A*(t^d)^j), fun j hj =>
    Ring.mul_inverse_cancel _ (hs _ ?_)⟩
  simpa only [map_sub, map_mul, map_pow, map_one, hA] using upper_ne a h j hj

end Four.GS
