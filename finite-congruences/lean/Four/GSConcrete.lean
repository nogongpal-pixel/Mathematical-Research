import Four.GSApply
import Four.GSJet

/-! Instantiate the regular ring, its quotient, and the residue map at Φₙ. -/
namespace Four.GS
open Polynomial
variable {n d D M m l b : ℕ} {r : ℤ}

lemma at_cyclotomic (a : Params d n D M m l r)
    (g : Expansion.GasperData (q^d) (q^r) (q^n) ((q^n)⁻¹) (q^(D+1)) d D M m l)
    (hb : b = M+1 ∨ b = n) :
    cyclotomic n ℚ ^ 4 ∣ (qSum d D r b).num := by
  letI : NeZero n := ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one a.hn)⟩
  obtain ⟨x, hx, hk, hy⟩ := coord (n := n)
  refine AdjoinRoot.mk_eq_zero.mp
    (cleared a g (AdjoinRoot.mk (ph n ^ 4)) (ev n) (fun _ => unit) ?_ hx hk ?_ hb)
  · simpa only [↓ev_mk, AdjoinRoot.mk_X] using (prim (n := n))
  · exact hy

end Four.GS
