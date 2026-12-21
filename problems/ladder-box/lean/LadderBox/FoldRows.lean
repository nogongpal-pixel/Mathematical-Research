import LadderBox.FoldJoint

noncomputable section
namespace LadderBox.OrderedGaps
open MeasureTheory Real Set LadderBox.Double
variable {n k p : ℕ} {x : ℝ} {i : Fin n}

private theorem rowThree_log {a s t : ℝ} (ha : 0 < a) (hs : 0 < s) (ht : 0 < t) :
    log (1+s*a⁻¹+t*a⁻¹+a⁻¹*(s*t)) - log (1+s*a⁻¹) - log (1+t*a⁻¹) =
    log ((1+(s+t+s*t)/a)/((1+s/a)*(1+t/a))) := by
  rw [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    show 1+s*a⁻¹+t*a⁻¹+a⁻¹*(s*t) = 1+(s+t+s*t)/a by ring, div_eq_mul_inv s,
    div_eq_mul_inv t]
  ring

private theorem rowFive_log {a s t : ℝ} (ha : 0 < a) (hs : 0 < s) (ht : 0 < t) :
    log (1+s*a+t*1+1*(s*t)) - log (1+s*a) - log (1+t*1) =
    log ((1+t+s*t+a*s)/((1+t)*(1+a*s))) := by
  rw [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    show 1+s*a+t*1+1*(s*t) = 1+t+s*t+a*s by ring, mul_comm s a, mul_one]
  ring

private theorem rowTen_log {a s t : ℝ} (ha : 0 < a) (hs : 0 < s) (ht : 0 < t) :
    log (1+s*1+t*1+a*(s*t)) - log (1+s*1) - log (1+t*1) =
    log ((1+s+t+a*s*t)/((1+s)*(1+t))) := by
  rw [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    show 1+s*1+t*1+a*(s*t) = 1+s+t+a*s*t by ring, mul_one, mul_one]
  ring

theorem row_f3 (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x) (hi : rowSite .f3 k p i) :
    Integrable (rowKernel .f3 x i) (ladderMeasure (Option (Fin n)) (Gap n)) ∧
    rowValue .f3 x i = ∫ r in Ioi (0 : ℝ), Double.p r * squareMean (rowThree (r/x)) := by
  have h := row_transport hx (row_distinct hkp hpn hi)
    (Ne.symm (Option.some_ne_none i)) rowThree (by unfold rowThree; fun_prop)
    (fun _ ha => rowThree_sign ha) (fun _ ha => rowThree_integrable ha)
    (rowThree_average_integrable hx)
  have he : rowKernel .f3 x i =ᵐ[ladderMeasure (Option (Fin n)) (Gap n)]
      rowLift x (rowLeft .f3 i) (rowRight .f3 i) none (some i) rowThree := by
    refine (ae_ladderMeasure _ _).mono fun w hw => ?_
    have ha := div_pos (div_pos (hw.1 none) (hw.1 (some i))) hx
    have hs := (hw.2 (rowLeft .f3 i)).1
    have ht := (hw.2 (rowRight .f3 i)).1
    simp only [rowKernel, rowLog, rowA, rowB, rowC, rowLift, rowThree]
    rw [show x * w.1 (some i) / w.1 none = (w.1 none / w.1 (some i) / x)⁻¹ by
      simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]; ring, rowThree_log ha hs ht]
    simp only [div_eq_inv_mul, mul_assoc]
  exact ⟨h.1.congr he.symm, (integral_congr_ae he).trans h.2⟩

theorem row_f5 (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x) (hi : rowSite .f5 k p i) :
    Integrable (rowKernel .f5 x i) (ladderMeasure (Option (Fin n)) (Gap n)) ∧
    rowValue .f5 x i = ∫ r in Ioi (0 : ℝ), Double.p r * squareMean (rowFive (r/x)) := by
  have h := row_transport hx (row_distinct hkp hpn hi)
    (Ne.symm (Option.some_ne_none i)) rowFive (by unfold rowFive; fun_prop)
    (fun _ ha => rowFive_sign ha) (fun _ ha => rowFive_integrable ha)
    (rowFive_average_integrable hx)
  have he : rowKernel .f5 x i =ᵐ[ladderMeasure (Option (Fin n)) (Gap n)]
      rowLift x (rowLeft .f5 i) (rowRight .f5 i) none (some i) rowFive := by
    refine (ae_ladderMeasure _ _).mono fun w hw => ?_
    have ha := div_pos (div_pos (hw.1 none) (hw.1 (some i))) hx
    have hs := (hw.2 (rowLeft .f5 i)).1
    have ht := (hw.2 (rowRight .f5 i)).1
    simp only [rowKernel, rowLog, rowA, rowB, rowC, rowLift, rowFive]
    rw [show w.1 none / (x * w.1 (some i)) = w.1 none / w.1 (some i) / x by
      rw [div_mul_eq_div_div_swap], rowFive_log ha hs ht]
    simp only [div_eq_inv_mul, mul_assoc]
  exact ⟨h.1.congr he.symm, (integral_congr_ae he).trans h.2⟩

theorem row_f10 (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x) (hi : rowSite .f10 k p i) :
    Integrable (rowKernel .f10 x i) (ladderMeasure (Option (Fin n)) (Gap n)) ∧
    rowValue .f10 x i = ∫ r in Ioi (0 : ℝ), Double.p r * squareMean (rowTen (r/x)) := by
  have h := row_transport hx (row_distinct hkp hpn hi)
    (Ne.symm (Option.some_ne_none i)) rowTen (by unfold rowTen; fun_prop)
    (fun _ ha => rowTen_sign ha) (fun _ ha => rowTen_integrable ha)
    (rowTen_average_integrable hx)
  have he : rowKernel .f10 x i =ᵐ[ladderMeasure (Option (Fin n)) (Gap n)]
      rowLift x (rowLeft .f10 i) (rowRight .f10 i) none (some i) rowTen := by
    refine (ae_ladderMeasure _ _).mono fun w hw => ?_
    have ha := div_pos (div_pos (hw.1 none) (hw.1 (some i))) hx
    have hs := (hw.2 (rowLeft .f10 i)).1
    have ht := (hw.2 (rowRight .f10 i)).1
    simp only [rowKernel, rowLog, rowA, rowB, rowC, rowLift, rowTen]
    rw [show w.1 none / (x * w.1 (some i)) = w.1 none / w.1 (some i) / x by
      rw [div_mul_eq_div_div_swap], rowTen_log ha hs ht]
    simp only [div_eq_inv_mul, mul_assoc]
  exact ⟨h.1.congr he.symm, (integral_congr_ae he).trans h.2⟩

end LadderBox.OrderedGaps
end
