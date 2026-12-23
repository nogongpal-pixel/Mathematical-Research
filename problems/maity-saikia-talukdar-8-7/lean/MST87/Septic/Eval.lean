import MST87.Septic.Core

/-!
Decode the packed value twice. Testing the low two bits of each digit
then proves vanishing at every pair of elements of a commutative
semiring in which 4 = 0.
-/
open Polynomial
namespace MST87.Septic.Eqn
variable {R : Type*} [CommSemiring R]

noncomputable def col (p : Eqn) (k : ℕ) : ℕ[X] := p.poly.map (evalRingHom k)
lemma col_coeff (p : Eqn) (k i : ℕ) :
    (p.col k).coeff i = (p.poly.coeff i).eval k :=
  (coeff_map _ _).trans rfl
lemma col_eval (p : Eqn) (k x : ℕ) :
    (p.col k).eval x = p.run k x := by
  rw [col, eval_map]
  exact poly_eval p k x

lemma coefficient_digit (p : Eqn) (b l : ℕ) (hb : 0 < b)
    (h0 : p.run 1 1 < b) (h1 : p.run b 1 < b^l) (j i : ℕ) :
    (p.poly.coeff j).coeff i =
      (p.run b (b^l) / (b^l)^j % b^l) / b^i % b := by
  rw [←col_eval] at h0 h1 ⊢
  have hm (j : ℕ) : (p.poly.coeff j).eval 1 < b := by
    simpa only [col_coeff] using (mass _ j).trans_lt h0
  rw [←digit (Nat.pow_pos hb) _ j (fun i => (mass _ i).trans_lt h1), col_coeff]
  exact digit hb _ i (fun a => (mass _ a).trans_lt (hm j))

lemma coeff_mod (p : Eqn) (w l d : ℕ) (hw : 2 ≤ w)
    (h0 : p.run 1 1 < 2^w)
    (h1 : p.run (2^w) 1 < (2^w)^l)
    (h2 : p.run (2^w) ((2^w)^l) < (2^w)^d)
    (h3 : p.run (2^w) ((2^w)^l) &&& msk (2^w) d = 0)
    (j i : ℕ) : (p.poly.coeff j).coeff i % 4 = 0 := by
  have h4 : 4 ∣ 2^w := pow_dvd_pow (2:ℕ) hw
  rw [coefficient_digit _ _ _ (Nat.two_pow_pos _) h0 h1, Nat.mod_mod_of_dvd _ h4]
  by_cases hi : i < l
  · have hs (n : ℕ) : n % ((2:ℕ)^w)^l / ((2:ℕ)^w)^i =
        n / ((2:ℕ)^w)^i % ((2:ℕ)^w)^(l-i) := by
      simpa only [← pow_add, Nat.add_sub_of_le hi.le] using
        Nat.mod_mul_right_div_self n (((2:ℕ)^w)^i) (((2:ℕ)^w)^(l-i))
    rw [hs, Nat.mod_mod_of_dvd _ (h4.trans (dvd_pow_self _ (by omega : l-i ≠ 0))),
       Nat.div_div_eq_div_mul, ← pow_mul (2^w:ℕ) l j, ← pow_add (2^w:ℕ)]
    exact read_mask _ _ _ _ hw h2 h3
  · rw [Nat.div_eq_of_lt ((Nat.mod_lt _ (Nat.pow_pos (Nat.two_pow_pos w))).trans_le
       (Nat.pow_le_pow_right (Nat.two_pow_pos _) (by omega))), Nat.zero_mod]

theorem vanish (p : Eqn) (h : ∀ j i, (p.poly.coeff j).coeff i % 4 = 0)
    (k x : R) (hR : (4:R) = 0) : p.run k x = 0 := by
  rw [←poly_eval, eval₂_eq_sum, Polynomial.sum]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  suffices eval₂ (Nat.castRingHom R) k (p.poly.coeff j) = 0 from
    (congrArg (· * x^j) this).trans (zero_mul _)
  rw [eval₂_eq_sum, Polynomial.sum]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero (h j i)
  simp only [hm, map_mul, map_ofNat, hR, zero_mul]

def verify (p : Eqn) (w l d : ℕ) : Bool :=
  let b := 2^w
  let m := b^l
  let high := b^d
  let v := p.run b m
  let mask := (3*high-3)/(b-1)
  decide (p.run 1 1 < b) && decide (p.run b 1 < m) &&
    decide (v < high) && ((v &&& mask) == 0)

theorem sound (p : Eqn) (w l d : ℕ) (hw : 2 ≤ w)
    (h : p.verify w l d = true) (k x : R) (hR : (4:R) = 0) :
    p.run k x = 0 := by
  have hw' : 3 < 2^w := Nat.pow_le_pow_right (show 2 > 0 by decide) hw
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,← msk_formula _ _ hw'] at h
  exact vanish p (coeff_mod _ _ _ _ hw h.1.1.1 h.1.1.2 h.1.2 h.2) k x hR


end MST87.Septic.Eqn
