import Four.GSParams
import Four.Expansion

namespace Four.GS
open Finset Terminate
variable {F : Type*} [Field F] {q : F} {d n D M m l : ℕ} {r : ℤ}

private theorem infinite_zpow (hi : ∀ j : ℕ, 0 < j → q^j ≠ 1)
    {i : ℤ} (h : q^i = 1) : i = 0 := by
  cases i with
  | ofNat j => exact congrArg (Int.ofNat) (Nat.eq_zero_of_not_pos fun hj =>
      hi j hj (by simpa only [Int.ofNat_eq_coe, zpow_natCast] using h))
  | negSucc j => exact False.elim (hi (j+1) (Nat.succ_pos _) (by simpa only [zpow_negSucc, inv_eq_one] using h))

private lemma nd (a : Params d n D M m l r) : ¬ (d : ℤ) ∣ r :=
  fun h => (Nat.ne_of_gt (show 1 < d from lt_of_lt_of_le (by decide) a.low))
    (a.cop.eq_one_of_dvd (Int.ofNat_dvd_left.mp h))

private lemma injz (hq : q ≠ 0) (hi : ∀ j : ℕ, 0 < j → q^j ≠ 1) {i j : ℤ}
    (h : q^i = q^j) : i = j :=
  sub_eq_zero.mp (infinite_zpow hi (by rw [zpow_sub₀ hq, h, div_self (zpow_ne_zero j hq)]))

private lemma aneq (a : Params d n D M m l r) (hq : q ≠ 0) (hi : ∀ j : ℕ, 0 < j → q^j ≠ 1)
    (s : ℕ) : 1-q^r*(q^d)^s ≠ 0 := fun h =>
  have eq : r + (d : ℤ)*s = 0 := infinite_zpow hi
    (by simpa only [zpow_add₀ hq, zpow_mul, zpow_natCast] using (sub_eq_zero.mp h).symm)
  nd a ⟨-(s:ℤ), by rw [mul_neg, ← eq_neg_of_add_eq_zero_left eq]⟩

private lemma nodes (a : Params d n D M m l r) (hq : q ≠ 0) (hi : ∀ j : ℕ, 0 < j → q^j ≠ 1) :
    Set.InjOn (node (q^d) (q^r)) (range (M+1)) := fun i _ j _ h =>
  have fact : ((q^d)^j - (q^d)^i)*(1-q^r*(q^d)^i*(q^d)^j) = 0 := by
    unfold node at h
    field_simp at h
    linear_combination h
  have hz : (q^d)^j - (q^d)^i = 0 := (mul_eq_zero.mp fact).resolve_right
    (by simpa only [pow_add, mul_assoc] using aneq a hq hi (i+j))
  have eq : (d : ℤ)*i = (d : ℤ)*j := injz hq hi
    (by simpa only [zpow_mul, zpow_natCast] using (sub_eq_zero.mp hz).symm)
  Int.ofNat_injective (mul_left_cancel₀ (Int.ofNat_ne_zero.mpr
    (Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 5) a.low))) eq)

private lemma mainP (a : Params d n D M m l r) (hq : q ≠ 0) (hi : ∀ j : ℕ, 0 < j → q^j ≠ 1)
    (k : ℕ) (_ : k ≤ M) :
    P (q^d) (q^d) k * P (q^d) (q^r*(q^d)^(M+1)) k ≠ 0 :=
  mul_ne_zero (prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr
    (by simpa only [pow_mul, pow_succ'] using (hi (d*(j+1))
      (Nat.mul_pos (lt_of_lt_of_le (by decide : 0 < 5) a.low) (Nat.succ_pos j))).symm))
    (prod_ne_zero_iff.mpr fun j _ =>
      by simpa only [pow_add _ (M+1) j, mul_assoc] using aneq a hq hi (M+1+j))

/-- A denominator factor can vanish only if its shift exponent equals d(j+1).
For a shift divisible by n this would imply n divides j+1, impossible for j < M. -/
private lemma den_pow (a : Params d n D M m l r) (hq : q ≠ 0) (hi : ∀ j : ℕ, 0 < j → q^j ≠ 1)
    {k : ℕ} (hk : k ≤ M) (e : ℤ) (hb : (n:ℤ) ∣ e ∨ ¬ (d:ℤ) ∣ e) :
    P (q^d) (q^d/q^e) k ≠ 0 :=
  prod_ne_zero_iff.mpr fun j hj h =>
    have hv : (d:ℤ)*(↑(j+1:ℕ)) = e := injz hq hi
      (by
        simpa only [zpow_mul, zpow_natCast, pow_succ'] using
          (div_eq_one_iff_eq (zpow_ne_zero e hq)).mp
            (by simpa only [div_mul_eq_mul_div] using (sub_eq_zero.mp h).symm))
    hb.elim (fun he => Nat.not_dvd_of_pos_of_lt (Nat.succ_pos j)
      (lt_of_le_of_lt ((mem_range.mp hj).trans_le hk) a.small)
      (a.dn.symm.dvd_of_dvd_mul_left (Int.ofNat_dvd.mp (by rw [Int.natCast_mul, hv]; exact he))))
      (fun he => he ⟨↑(j+1:ℕ), hv.symm⟩)

private lemma denom (a : Params d n D M m l r) (hq : q ≠ 0) (hi : ∀ j : ℕ, 0 < j → q^j ≠ 1)
    (u : ℕ) (_ : u ≤ 1) (i : ℕ) (_ : i ∈ range (m+2)) (k : ℕ) (hk : k ≤ M) :
    P (q^d) (q^d/Y (q^n) u i) k * P (q^d) (q^d/Z (q^n) (q^(D+1)) m u i) k ≠ 0 :=
  have one : P (q^d) (q^d/q^n) k ≠ 0 :=
    by simpa only [zpow_natCast] using den_pow a hq hi hk ↑n (.inl (dvd_refl _))
  have plus : P (q^d) (q^d/(q^n*(q^n)^u)) k ≠ 0 :=
    by simpa only [zpow_add₀ hq, zpow_mul, zpow_natCast] using
      den_pow a hq hi hk (n+(n:ℤ)*u) (.inl (dvd_add (dvd_refl _) (dvd_mul_right _ _)))
  have minus : P (q^d) (q^d/(q^n/(q^n)^u)) k ≠ 0 :=
    by simpa only [zpow_sub₀ hq, zpow_mul, zpow_natCast] using
      den_pow a hq hi hk (n-(n:ℤ)*u) (.inl (dvd_sub (dvd_refl _) (dvd_mul_right _ _)))
  have last : P (q^d) (q^d/q^(D+1)) k ≠ 0 :=
    have hD := a.hD
    have eq : r = (d:ℤ) - 2 * ↑(D+1:ℕ) := by omega
    have hn : ¬ (d:ℤ) ∣ ↑(D+1:ℕ) :=
      fun h => nd a (eq.symm ▸ dvd_sub (dvd_refl (d:ℤ)) (dvd_mul_of_dvd_right h 2))
    by simpa only [zpow_natCast] using den_pow a hq hi hk ↑(D+1:ℕ) (.inr hn)
  mul_ne_zero (by unfold Y; split <;> assumption) (by unfold Z; split_ifs <;> assumption)

/-- Verify the terminating parameters and all interpolation denominators
in any field where q is nonzero and has infinite order. -/
theorem gasper (a : Params d n D M m l r) (hq : q ≠ 0) (hi : ∀ j : ℕ, 0 < j → q^j ≠ 1) :
    Expansion.GasperData (q^d) (q^r) (q^n) ((q^n)⁻¹) (q^(D+1)) d D M m l := by
  refine ⟨pow_ne_zero d hq, nodes a hq hi, a.bal, a.pos, ?_, ?_, ?_, ?_, mainP a hq hi, denom a hq hi⟩
  all_goals simp only [← zpow_natCast, ← zpow_neg, ← zpow_mul, ← zpow_add₀ hq, ← zpow_sub₀ hq]
  all_goals apply congrArg (fun e : ℤ => q^e)
  · linear_combination a.stop
  · linear_combination -a.hL
  · apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 from by decide)
    have hL := a.hL
    push_cast at hL ⊢
    linear_combination a.hD - hL
  · have hD := a.hD
    omega

end Four.GS
