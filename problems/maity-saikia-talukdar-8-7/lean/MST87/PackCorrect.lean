import MST87.PackPoly
import MST87.PackEval

namespace MST87.Packed
noncomputable section
open Polynomial

def radix : ℤ := 2^width

def Rep (p : ℤ[X]) (x : ℕ) : Prop := p.eval radix ≡ (x:ℤ) [ZMOD (cap:ℤ)]

theorem cut_congr (n : ℕ) : (n:ℤ) ≡ cut n [ZMOD (cap:ℤ)] := by
  rw [Int.natCast_modEq_iff, cut, cap, Nat.shiftLeft_eq, one_mul,
    Nat.and_two_pow_sub_one_eq_mod, Nat.ModEq, Nat.mod_mod]

theorem Rep.mul {p q : ℤ[X]} {x y : ℕ} (h : Rep p x) (k : Rep q y) : Rep (p*q) (pp x y) := by
  rw [Rep, pp, eval_mul]
  exact (Int.ModEq.mul h k).trans (by simpa only [Nat.cast_mul] using cut_congr (x*y))

private lemma shift_value (x k : ℕ) :
    (↑(x + ((3*x) <<< (k*width))) : ℤ) = x * (1 + 3 * radix^k) := by
  rw [Nat.shiftLeft_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_ofNat, radix, ← pow_mul, Nat.mul_comm k width, mul_add, mul_one,
      mul_comm (3:ℤ), mul_assoc]

theorem rep_pack (d N : ℕ) : Rep (pprod N d) (pack d N) := by
  induction N with
  | zero => simp [Rep, pprod, pack]
  | succ i ih =>
    rw [Rep, pprod, Finset.prod_range_succ, ← pprod, pack, eval_mul, eval_add,
      eval_one, eval_mul, eval_pow, eval_X, eval_ofNat]
    exact (Int.ModEq.mul ih (Int.ModEq.refl _)).trans
      (by rw [← shift_value] ; exact cut_congr _)

private theorem rep_join {p q : ℤ[X]} {x y : ℕ} (h : Rep p x) (k : Rep q y) :
    Rep (p^14 * q^3)
      (let a := pp x x
       let b := pp a a
       let c := pp b b
       pp (pp (pp c b) a) (pp y (pp y y))) := by
  let a := h.mul h
  let b := a.mul a
  simpa only [show p*p*(p*p)*(p*p*(p*p))*(p*p*(p*p))*(p*p)*(q*(q*q)) = p^14*q^3 by ring]
    using ((((b.mul b).mul b).mul a).mul (k.mul (k.mul k)))

def mainPoly := pprod 1117 1 ^ 14 * pprod 372 3 ^ 3

theorem rep_main : Rep mainPoly pr := rep_join (rep_pack 1 1117) (rep_pack 3 372)

theorem mainPoly_cast : (mainPoly : PS) = PF 1117 1 ^ 14 * PF 372 3 ^ 3 := by
  simp only [mainPoly, coe_mul, coe_pow, pprod_cast]

lemma cap_value : (cap:ℤ) = radix^length := by
  rw [cap, Nat.shiftLeft_eq, one_mul, Nat.cast_pow, Nat.cast_ofNat, radix, pow_mul]

lemma digit_value (x i : ℕ) (h : digit x i = 0) : ((x:ℤ) / radix^i) ≡ 0 [ZMOD 4] := by
  simpa only [digit, Nat.shiftRight_eq_div_pow, Int.natCast_emod,
    Int.natCast_ediv, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_zero, Nat.mul_comm i width, pow_mul,
    radix, Int.ModEq, Int.zero_emod] using congrArg (fun z : ℕ => (z:ℤ)) h

theorem checked (x n i B : ℕ) (h : check x n = true)
    (hi : i < n) (hB : B=18 ∨ B=32 ∨ B=39) : digit x (49*i+B) = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [check, Bool.and_eq_true, beq_iff_eq] at h
    exact (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)).elim (ih h.2) fun e =>
      e.symm ▸ hB.elim (fun a => a.symm ▸ h.1.1.1)
        (fun o => o.elim (fun b => b.symm ▸ h.1.1.2) (fun c => c.symm ▸ h.1.2))
end
end MST87.Packed
