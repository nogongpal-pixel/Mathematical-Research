import DK.Convert
import DK.Semi
import Mathlib.Tactic.LinearCombination

/-! The final two Durfee blocks and the two terms reserved for the recurrence. -/
noncomputable section
namespace DK
open Finset
set_option maxHeartbeats 1500000

theorem Pos.congr {f g : R} (hf : Pos f) (e : g = f) : Pos g := e.symm ▸ hf

private theorem rec_first (a l : ℕ) :
    recip a (l+1) = geom a * recip (a+1) l := by
  simp only [recip, prod_range_succ', Nat.add_zero, Nat.add_right_comm a _ 1,
    ← Nat.add_assoc, mul_comm]

private theorem rec_last (a l : ℕ) :
    recip a (l+1) = recip a l * geom (a+l) := Finset.prod_range_succ _ _

private theorem min_first (a l : ℕ) :
    minus a (l+1) = (1-q^a)*minus (a+1) l := by
  simp only [minus, prod_range_succ', Nat.add_zero, Nat.add_right_comm a _ 1,
    ← Nat.add_assoc, mul_comm]

private theorem min_last (a l : ℕ) :
    minus a (l+1) = minus a l * (1-q^(a+l)) := Finset.prod_range_succ _ _

theorem last_block (t : ℕ) :
    (1-q)*block (t+2) (t+2) (t+1) =
    q^(2*(t+1)*(2*t+3)) * (H (t+2)-q) := by
  rw [block_conv (by omega) (by omega)]
  simp only [H, B, show t+2-1+1-(t+1)=1 by omega, Nat.add_sub_cancel, min_first 1 t,
    pow_one, rec_last (t+2) (t+1), show 2*(t+1)+1=t+2+(t+1) by omega]
  rw [mul_assoc (1-q) (minus _ _) (recip _ _), minus_cancel (by decide : 0 < 2) t,
    show 1 + q^(t+2+(t+1)) * geom (t+2+(t+1)) = geom (t+2+(t+1)) by
      linear_combination -geom_cancel (by omega : 0 < t+2+(t+1))]
  ring

theorem pen_prod (t : ℕ) : B (t+1) (t+1) (t+2) = recip (t+3) t := by
  simp only [B, show t+2+1-(t+1)=2 by omega, Nat.add_sub_cancel, min_last,
    rec_first (t+1+1) t, show 2+t=t+1+1 by omega]
  linear_combination (1-q^(t+2))*geom (t+2)*recip (t+3) t * minus_cancel (by decide : 0<2) t +
    recip (t+3) t * geom_cancel (by omega : 0<t+2)


private theorem pos_extra {a : ℕ} (ha : 0 < a) (l : ℕ) : Pos (recip a l - 1) := by
  induction l with
  | zero => simp [recip, pos_zero]
  | succ l ih =>
    exact (ih.add ((pos_recip ha l).mul
      ((pos_pow (a+l)).mul (pos_geom (by omega : 0 < a+l))))).congr (by
        rw [rec_last]
        linear_combination recip a l * geom_cancel (by omega : 0 < a+l))

private theorem two_terms {a : ℕ} (ha : 0 < a) :
    Pos (geom a - q^(2*a) - q^(5*a)) :=
  ((((pos_one.add (pos_pow a)).add (pos_pow (3*a))).add (pos_pow (4*a))).add
    ((pos_pow (6*a)).mul (pos_geom ha))).congr (by
      linear_combination (1 + q^a + q^(2*a) + q^(3*a) + q^(4*a) + q^(5*a)) * geom_cancel ha)


/-- Two explicit summands, allowing the endpoint n = 3. -/
private theorem reserve (t : ℕ) :
    Pos (recip (t+3) (t+1) - q^(2*t+3+2*(t+3)) - q^(2*t+3+5*(t+3))) := by
  have h : 0 < t+3 := by omega
  have p : Pos (recip (t+3) (t+1) - q^(2*(t+3)) - q^(5*(t+3))) :=
    ((two_terms h).add ((pos_geom h).mul (pos_extra (by omega : 0<t+3+1) t))).congr
      (by rw [rec_first]; ring)
  exact ((pos_chop h (by omega : t+3 ≤ 2*t+3)
    (by omega : 2*t+3 < t+3+(t+1))).add ((pos_pow (2*t+3)).mul p)).congr (by ring)

def lastExp (t : ℕ) := 2*(t+2)*(2*t+5)

theorem pen_bound (t : ℕ) :
    Pos ((1-q) * block (t+3) (t+3) (t+1) - q^(2*(t+1)*(2*t+4)) -
      q^(lastExp t) * (q + q^(3*(t+3)+1))) := by
  rw [block_conv (by omega) (by omega), show t+3-1=t+2 by omega, pen_prod]
  exact (((pos_pow (2*(t+1)*(2*t+4))).mul (pos_extra (by omega : 0 < t+3) t)).add
    ((pos_pow ((2*t+3)*(2*t+4))).mul (reserve t))).congr (by
      rw [rec_last, show 2*(t+1)+1=t+3+t by omega]
      unfold lastExp
      ring)

end DK
