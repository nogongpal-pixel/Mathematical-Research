import LadderBox.Fourth
import LadderBox.PairRates
import LadderBox.SingletonRates

/-! # Combining the averaged scalar rows of Sections 4 and 5 -/
noncomputable section
namespace LadderBox.Rates
open Sector Real

/-- Scalar entries in the two boundary tables. The fields here are variables,
so the algebraic theorem below keeps the integral identifications explicit. -/
structure Values where
  A : ℝ
  A' : ℝ
  B : ℝ
  B' : ℝ
  K : ℝ
  K' : ℝ
  Jxx : ℝ
  Jz1 : ℝ
  J1z : ℝ
  v₃ : ℝ
  v₅ : ℝ
  v₉ : ℝ
  v₁₀ : ℝ
  v₁₁ : ℝ

def xy (n : ℕ) (x : ℝ) (v : Values) :=
  mean n (BX n)*log x*Scalar.I x + mean n (X n)*(v.A-v.K) -
    2*mean n (X₂ n)*v.B - mean n (X₂ n)*Scalar.T x +
  mean n (BY n)*log x*Scalar.I x⁻¹ - 2*mean n (kY n)*v.A' +
    mean n (Y n)*(-v.B'-v.K') - mean n (Y₂ n)*Scalar.T x⁻¹ +
  mean n (F₁ n)*(Scalar.T x+v.Jxx) + mean n (F₂ n)*Scalar.T x +
    mean n (F₄ n)*v.Jz1 + mean n (F₆ n)*v.J1z

def wz (n : ℕ) (x : ℝ) (v : Values) :=
  (mean n (F₇ n) + 2*mean n (F₁₂ n) - 2*mean n (W₂ n) - mean n (W n))*zetaNat 3 +
    mean n (BW n)*zetaNat 2*log x +
  mean n (F₉ n)*v.v₉ + mean n (F₁₁ n)*v.v₁₁ +
    (3*mean n (F₈ n) - mean n (Z n) - 3*mean n (Z₂ n))*zetaNat 3/4 +
    mean n (BZ n)*zetaNat 2*log x/2

def cross (n : ℕ) (v : Values) :=
  mean n (F₃ n)*v.v₃ + mean n (F₅ n)*v.v₅ + mean n (F₁₀ n)*v.v₁₀

/-- Sufficient scalar identities. The last one requires matching the three
crossed entries to the subtracted quadrants in Section 5. -/
structure ScalarRelations (x : ℝ) (v : Values) : Prop where
  fold : v.A + v.B' = zetaNat 2*log x - zetaNat 3
  fold' : v.A' + v.B = -zetaNat 2*log x - zetaNat 3
  square : v.K = log x*Scalar.I x - Scalar.T x - 2*v.B
  square' : v.K' = -log x*Scalar.I x⁻¹ - Scalar.T x⁻¹ - 2*v.B'
  score : v.Jxx + v.Jz1 + v.J1z = zetaNat 2*log x + zetaNat 3 + Scalar.T x⁻¹
  reflect : v.v₉ + v.v₁₁ = zetaNat 3
  across : v.v₃ + 2*v.v₅ + v.v₁₀ =
    ∫ r in Set.Ioi (0 : ℝ), Double.p r * Double.G (r/x)

variable {n : ℕ} {x : ℝ} {v : Values}
set_option maxHeartbeats 800000 in
theorem xy_eval (hn : 0 < n) (hx : 0 < x) (h : ScalarRelations x v) :
    xy n x v = (M n+3*J n)*zetaNat 2*log x+(3*J n-M n)*zetaNat 3 -
      2*P n*(log x)^3/3 := by
  have ht := Scalar.T_inversion hx
  rw [Scalar.I_inversion_zeta hx] at ht
  rw [xy, mean_X hn, mean_Y hn, mean_X₂ hn, mean_Y₂ hn, mean_kY hn,
    mean_BX hn, mean_BY hn, mean_F₁ hn, mean_F₂ hn, mean_F₄ hn, mean_F₆ hn,
    h.square, h.square']
  rw [eq_sub_of_add_eq' h.score, eq_sub_of_add_eq' h.fold', eq_sub_of_add_eq' h.fold,
    eq_sub_of_add_eq' (Scalar.I_inversion_zeta hx),
    show Scalar.T x⁻¹ = Scalar.T x - log x * (2*zetaNat 2 + log x ^ 2 / 2) +
      log x ^ 3 / 3 by linarith]
  ring

theorem cross_eval (hn : 0 < n) (hx : 0 < x) (h : ScalarRelations x v) :
    cross n v = D n * (2 * zetaNat 3 - (log x)^3 / 6 - Double.H x) := by
  rw [cross, mean_F₃ hn, mean_F₅ hn, mean_F₁₀ hn,
    ← Double.across_zeta hx, ← h.across]
  ring

set_option maxHeartbeats 1000000 in
theorem rows_eval (hn : 0 < n) (hx : 0 < x) (h : ScalarRelations x v) :
    xy n x v + wz n x v + cross n v = Ordered.boundaryClosed n x := by
  rw [xy_eval hn hx h, cross_eval hn hx h, wz, mean_F₇ hn, mean_F₁₂ hn, mean_W₂ hn,
    mean_W hn, mean_BW hn, mean_F₉ hn, mean_F₁₁ hn, mean_F₈ hn, mean_Z hn, mean_Z₂ hn,
    mean_BZ hn, eq_sub_of_add_eq' h.reflect]
  unfold Ordered.boundaryClosed Assembly.boundary M J P D
  ring

/-- A sufficient condition for the fourth coefficient. Neither of the
two boundary hypotheses is part of the unconditional first-three result. -/
theorem fourth_of_rows (hx : 0 < x) (h : ScalarRelations x v)
    (he : OrderedGaps.meanBoundary (n+1) x =
      xy (n+1) x v + wz (n+1) x v + cross (n+1) v) :
    Ordered.cubicEstimate n x (Ordered.fourthClosed (n+1) x) :=
  (Ordered.fourth_iff_boundary n hx).mpr (he.trans (rows_eval (Nat.succ_pos n) hx h))

end LadderBox.Rates
end
