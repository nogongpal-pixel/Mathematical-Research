import Four.Expansion

/-!
The shifted denominators are units in a ring whose residue map detects
units. Their images in a field give both specialized families of summands.
-/

namespace Four.GS
open Finset Expansion Terminate

variable {S K F : Type*} [CommRing S] [Field K] [Field F]

lemma inv_exists (ρ : S →+* K) (hs : ∀ t : S, ρ t ≠ 0 → IsUnit t)
    {t : S} (ht : ρ t ≠ 0) : ∃ b : S, t*b = 1 :=
  isUnit_iff_exists_inv.mp (hs t ht)

theorem lifts (ι : S →+* F) (ρ : S →+* K) (hs : ∀ t : S, ρ t ≠ 0 → IsUnit t)
    {q A C y v : S} {d n M D m : ℕ} (hv : y*v=1) (hy : ρ y=1)
    (hd : d=2*m+5) (hm : M < n) (hp : ∀ j : ℕ, 0 < j → j < n → (ρ q ^ d)^j ≠ 1) :
    ∃ T : ℕ → ℕ → S, ∀ u ≤ 1, ∀ k ≤ M, ι (T u k) =
      ι C * specialized (ι q ^ d) (ι A) (ι v ^ (d-2)) (ι y) D m u k := by
  refine ⟨fun u k => C * ((1-A*(q^d)^(2*k))*(q^d)^(D*k)*
    (block (q^d) A y v d u k * Ring.inverse (block (q^d) (q^d) v y d u k))),
    fun u _ k hk => ?_⟩
  have h₀ : shiftedProd (ρ q ^ d) (ρ q ^ d) 1 k ≠ 0 :=
    prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr (Ne.symm
      (ne_of_eq_of_ne ((mul_one _).trans (pow_succ' _ j).symm)
        (hp (j+1) (Nat.succ_pos j) (lt_of_le_of_lt
          (Nat.le_trans (mem_range.mp hj) hk) hm))))
  have hρ : ρ v = 1 := by simpa only [map_mul, hy, one_mul, map_one] using congrArg ρ hv
  have hden : ρ (block (q^d) (q^d) v y d u k) ≠ 0 := by
    simpa only [↓map_block, map_pow, hρ, hy, block, one_pow, one_mul] using
      mul_ne_zero (mul_ne_zero h₀ h₀) (mul_ne_zero (mul_ne_zero h₀ h₀) (pow_ne_zero (d-4) h₀))
  have hi : ι (Ring.inverse (block (q^d) (q^d) v y d u k)) =
      (ι (block (q^d) (q^d) v y d u k))⁻¹ :=
    eq_inv_of_mul_eq_one_right ((map_mul ι _ _).symm.trans
      ((congrArg ι (Ring.mul_inverse_cancel _ (hs _ hden))).trans (map_one ι)))
  have hι : ι y * ι v = 1 := by simpa only [map_mul, map_one] using congrArg ι hv
  simp only [specialized_eq hd _ _ _ _ hι, map_mul, map_sub, map_one, map_block,
    map_pow, hi, div_eq_mul_inv]

end Four.GS
