import LadderBox.CubicValues
import LadderBox.FoldRows
import LadderBox.SimpleRows
import LadderBox.JRows

/-! # All two-gap boundary integrals for an arbitrary ordered sector -/
noncomputable section
namespace LadderBox.OrderedGaps

theorem double_evaluation {n k p : ℕ} {x : ℝ} (hkp : k ≤ p) (hpn : p ≤ n)
    (hx : 0 < x) (i : Fin n) (r : PairRow) (h : rowSite r k p i) :
    RowResult r x i (pairEntry x (Obs.values x) r) := by
  cases r with
  | f1aF => exact f1aF_eval hkp hpn hx h
  | f1aT => exact f1aT_eval hkp hpn hx h
  | f1bF => exact row_f1bF hkp hpn hx h
  | f1bT => exact row_f1bT hkp hpn hx h
  | f2 => exact f2_eval hkp hpn hx h
  | f3 => exact row_f3 hkp hpn hx h
  | f4 => exact row_f4 hkp hpn hx h
  | f5 => exact row_f5 hkp hpn hx h
  | f6 => exact row_f6 hkp hpn hx h
  | f7 =>
    have hr := row_f7 hkp hpn hx h
    rw [Obs.J_one] at hr
    exact hr
  | f8m => exact f8m_eval hkp hpn x h
  | f8a => exact f8a_eval hkp hpn x h
  | f8b => exact f8b_eval hkp hpn x h
  | f9 => exact row_nine hkp hpn x h
  | f10 => exact row_f10 hkp hpn hx h
  | f11 => exact row_eleven hkp hpn x h
  | f12 => exact f12_eval hkp hpn x h

end LadderBox.OrderedGaps
end
