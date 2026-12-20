import Jha.CDefs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Intervals

/-! Reflection of the rational certificate on the opposite side of the finite triangle. -/
namespace Jha.C
noncomputable section
open Finset TrivSqZeroExt
variable {p : ℕ} [Fact p.Prime]

private lemma reverse_rise (w : A p) (r : ℕ) :
    rise (-(r : A p)-w) (r+1) = (-1)^(r+1) * rise w (r+1) := by
  unfold rise
  rw [← prod_range_reflect (fun i : ℕ => -(r : A p)-w + i) (r+1)]
  calc
    _ = ∏ i ∈ range (r+1), (-1 : A p) * (w + i) := by
      apply prod_congr rfl
      intro i hi
      have hir : i ≤ r := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [Nat.add_sub_cancel, Nat.cast_sub hir]
      ring
    _ = _ := by rw [prod_mul_distrib, prod_const, card_range]

private lemma reverse_U (w : A p) (n : ℕ) :
    U n (-(n : A p)-w) = U n w := by
  have hr : -(n : A p)-w-2*n = -((5*n : ℕ) : A p)-(w-2*n) := by
    push_cast
    ring
  unfold U
  rw [hr, reverse_rise, reverse_rise]
  rw [show 5*n+1 = n+1+4*n by omega, pow_add,
    (show Even (4*n) from ⟨2*n, by omega⟩).neg_one_pow, mul_one,
    show n+1+4*n = 5*n+1 by omega]
  rcases neg_one_pow_eq_or (A p) (n+1) with h|h
  · rw [h, one_mul, one_mul]
  · rw [h, neg_one_mul, neg_one_mul, (show Odd 5 from ⟨2,rfl⟩).neg_pow,
        TrivSqZeroExt.inv_neg (x := rise w (n+1)^5)]
    ring

private lemma certificate_diff (a w : A p) :
    -(w-2*a-1)*P (a+1) (w-1) - -(-a-w-2*a-1)*P (a+1) (-a-w-1) =
      (2*w+a)*(4*a+2)^5 := by
  unfold P Q
  ring

private lemma reverse_G (w : A p) (n : ℕ) (hd : (D p n).fst ≠ 0) :
    G n w - G n (-(n : A p)-w) = F n w := by
  unfold G F
  rw [reverse_U, ← sub_mul, ← sub_mul, certificate_diff]
  unfold D at *
  rw [mul_assoc (2*w+n), TrivSqZeroExt.mul_inv_cancel (x := (4*(n : A p)+2)^5) hd, mul_one]

/-- Send ε to −ε and preserve the constant component. -/
private def flipJet (p : ℕ) : A p →ₐ[ZMod p] A p :=
  TrivSqZeroExt.map (-(LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p))

private lemma flip_snd (x : A p) : snd (flipJet p x) = -snd x := by
  rw [flipJet, snd_map]
  rfl

private lemma flip_inv (x : A p) : flipJet p x⁻¹ = (flipJet p x)⁻¹ := by
  apply TrivSqZeroExt.ext
  · simp only [flipJet, fst_map, fst_inv]
  · rw [flip_snd, snd_inv, snd_inv, flip_snd]
    simp only [flipJet, fst_map, smul_neg, neg_neg]

private lemma flip_G (n : ℕ) (w : A p) : flipJet p (G n w) = G n (flipJet p w) := by
  simp only [G, P, Q, D, U, rise, coeff, map_mul, map_neg, map_add, map_sub, map_ofNat,
    map_one, map_natCast, map_pow, map_prod, flip_inv]

private lemma flip_pt {m n : ℕ} (hm : 2*m+1=p) (hn : n < m) :
    flipJet p (pt p (m+1)) = -(n : A p) - pt p (m-n) := by
  have hp : (p : A p) = 0 := by
    apply TrivSqZeroExt.ext
    · rw [fst_natCast, ZMod.natCast_self, fst_zero]
    · rw [snd_natCast, snd_zero]
  have h : (2 : A p) * m + 1 = 0 := by
    have hc : ((2*m+1 : ℕ) : A p) = p := congrArg Nat.cast hm
    push_cast at hc
    exact hc.trans hp
  have heps : flipJet p DualNumber.eps = -DualNumber.eps := by
    apply TrivSqZeroExt.ext
    · simp only [flipJet, fst_map, fst_neg, DualNumber.fst_eps, neg_zero]
    · rw [flip_snd, snd_neg]
  rw [pt, pt, map_add, map_natCast, heps, Nat.cast_sub hn.le, Nat.cast_succ]
  linear_combination h

/-- At the reflected endpoints the two first-order terms add to that of F. -/
theorem reflected {p m n : ℕ} [Fact p.Prime] (hp : 5 < p) (hm : 2*m+1=p) (hn : n < m) :
    g p n (m+1) = f p n (m-n) - g p n (m-n) := by
  have hn' : ((2*n+1 : ℕ) : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff _ _).mp (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have htwo : ((2 : ℕ) : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff _ _).mp (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have hd : (D p n).fst ≠ 0 := by
    rw [D, fst_pow]
    apply pow_ne_zero
    rw [show (4 : A p)*n+2 = ((2 : ℕ) : A p)*((2*n+1 : ℕ) : A p) by push_cast; ring,
      fst_mul, fst_natCast, fst_natCast]
    exact mul_ne_zero htwo hn'
  have h := congrArg snd (reverse_G (pt p (m-n)) n hd)
  rw [← flip_pt hm hn, ← flip_G, snd_sub, flip_snd, sub_neg_eq_add] at h
  unfold g f
  exact eq_sub_of_add_eq (by rw [add_comm]; exact h)

end
end Jha.C
