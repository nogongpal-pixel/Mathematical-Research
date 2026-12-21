import LadderBox.ProductLog
import LadderBox.CubePair

/-! # Product-only two-gap expectations with and without an exponential ratio -/
noncomputable section
namespace LadderBox.OrderedGaps
open MeasureTheory Real Obs Ratio

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {a b : ι} {u v : κ} {x : ℝ}

private def doubleRatio (a b : ι) (u v : κ) (x : ℝ) (w : (κ → ℝ) × (ι → ℝ)) :=
  (∏ j, exp (-w.1 j)) * (w.2 a * w.2 b)⁻¹ *
    log (1 + (x * w.1 u / w.1 v) * (w.2 a * w.2 b))

omit [Fintype ι] in
private theorem conditional_two (huv : u ≠ v) (hx : 0 < x) (y : ι → ℝ)
    (ha : 0 < y a) (hb : 0 < y b) :
    Integrable (fun t => doubleRatio a b u v x (t,y)) (positiveOrthant κ) ∧
    (∫ t, doubleRatio a b u v x (t,y) ∂positiveOrthant κ) =
      Scalar.f (x * y a * y b)/(y a * y b) := by
  have hxy := mul_pos (mul_pos hx ha) hb
  have he : (fun t : κ → ℝ => doubleRatio a b u v x (t,y)) =
      (fun t => (∏ j, exp (-t j)) * log (1 + (x*y a*y b)*(t u/t v)) / (y a * y b)) := by
    funext t
    simp only [doubleRatio, div_eq_mul_inv, mul_left_comm, mul_comm, mul_assoc]
  rw [he, integral_div, gamma_log_expectation huv hxy]
  exact ⟨(gamma_log_integrable huv hxy).div_const _, rfl⟩

private theorem double_ratio_eval (hab : a ≠ b) (huv : u ≠ v) (hx : 0 < x) :
    Integrable (doubleRatio a b u v x) (ladderMeasure κ ι) ∧
    (∫ w, doubleRatio a b u v x w ∂ladderMeasure κ ι) = Scalar.T x := by
  have hm : Measurable (doubleRatio a b u v x) := by unfold doubleRatio; fun_prop
  have hi : Integrable (doubleRatio a b u v x) (ladderMeasure κ ι) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr
      ⟨(ae_unitCube ι).mono fun y hy => (conditional_two huv hx y (hy a).1 (hy b).1).1, ?_⟩
    refine ((Double.cubePair_preserving hab).integrable_comp_of_integrable (jointF hx)).congr ?_
    filter_upwards [ae_unitCube ι] with y hy
    change Scalar.f (x * y a * y b)/(y a * y b) = _
    rw [← (conditional_two huv hx y (hy a).1 (hy b).1).2]
    refine integral_congr_ae ?_
    filter_upwards [ae_positiveOrthant κ] with t ht
    have hp := mul_pos (hy a).1 (hy b).1
    exact (norm_of_nonneg (show 0 ≤ doubleRatio a b u v x (t,y) from
      mul_nonneg (mul_nonneg (Finset.prod_nonneg (fun _ _ => (exp_pos _).le))
        (inv_pos.mpr hp).le) (log_nonneg (le_add_of_nonneg_right
          (mul_pos (div_pos (mul_pos hx (ht u)) (ht v)) hp).le)))).symm
  refine ⟨hi, (integral_prod_symm _ hi).trans ?_⟩
  exact (integral_congr_ae ((ae_unitCube ι).mono fun y hy =>
    (conditional_two huv hx y (hy a).1 (hy b).1).2)).trans
      ((Double.cubePair_integral hab (jointF hx)).trans
        ((integral_prod _ (jointF hx)).trans (integralF hx)))

variable {n k p : ℕ} {i : Fin n} {r : PairRow}

/-- Both the absolute convergence and the value of a single row. -/
def RowResult (r : PairRow) (x : ℝ) (i : Fin n) (v : ℝ) : Prop :=
  Integrable (rowKernel r x i) (ladderMeasure (Option (Fin n)) (Gap n)) ∧
  rowValue r x i = v

private theorem row_ratio_eval {u v : Option (Fin n)} {z : ℝ}
    (hne : rowLeft r i ≠ rowRight r i) (huv : u ≠ v) (hz : 0 < z)
    (h : ∀ t, rowA r x t i = 0 ∧ rowB r x t i = 0 ∧ rowC r x t i = z*t u/t v) :
    RowResult r x i (Scalar.T z) := by
  have he : rowKernel r x i = doubleRatio (rowLeft r i) (rowRight r i) u v z := by
    funext w
    obtain ⟨ha,hb,hc⟩ := h w.1
    simp [rowKernel, rowLog, ha, hb, hc, doubleRatio]
  rw [RowResult, rowValue, he]
  exact double_ratio_eval hne huv hz

theorem f1aF_eval (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x)
    (h : rowSite .f1aF k p i) :
    RowResult .f1aF x i (Scalar.T x) :=
  row_ratio_eval (row_distinct hkp hpn h) (Option.some_ne_none i) hx fun _ => ⟨rfl,rfl,rfl⟩

theorem f1aT_eval (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x)
    (h : rowSite .f1aT k p i) :
    RowResult .f1aT x i (Scalar.T x) :=
  row_ratio_eval (row_distinct hkp hpn h) (Option.some_ne_none i) hx fun _ => ⟨rfl,rfl,rfl⟩

theorem f2_eval (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x)
    (h : rowSite .f2 k p i) :
    RowResult .f2 x i (Scalar.T x) :=
  row_ratio_eval (row_distinct hkp hpn h) (Option.some_ne_none i) hx fun _ => ⟨rfl,rfl,rfl⟩

theorem f12_eval (hkp : k ≤ p) (hpn : p ≤ n) (x : ℝ)
    (h : rowSite .f12 k p i) :
    RowResult .f12 x i (2 * LadderBox.Sector.zetaNat 3) := by
  have hp : some (previousSite i) ≠ some i := by
    simp [previousSite, Fin.ext_iff]
    change p < i.val at h
    omega
  rw [← Scalar.T_one_zeta]
  exact row_ratio_eval (row_distinct hkp hpn h) hp zero_lt_one
    fun _ => ⟨rfl, rfl, by rw [one_mul]; rfl⟩

private theorem row_unit_eval (hne : rowLeft r i ≠ rowRight r i)
    (h : ∀ t, rowA r x t i = 0 ∧ rowB r x t i = 0 ∧ rowC r x t i = 1) :
    RowResult r x i (3 * LadderBox.Sector.zetaNat 3 / 4) := by
  let g := fun y : Gap n → ℝ => unitProduct (y (rowLeft r i), y (rowRight r i))
  let f := fun t : Option (Fin n) → ℝ => ∏ j, exp (-t j)
  have he : rowKernel r x i = fun w => f w.1 * g w.2 := by
    funext w
    obtain ⟨ha,hb,hc⟩ := h w.1
    simp [rowKernel, rowLog, ha, hb, hc, f, g, unitProduct, div_eq_mul_inv,
      mul_left_comm, mul_comm, mul_assoc]
  rw [RowResult, rowValue, he]
  refine ⟨(gamma_integrable _).mul_prod
    ((Double.cubePair_preserving hne).integrable_comp_of_integrable unitProduct_int), ?_⟩
  rw [ladderMeasure, integral_prod_mul f g, show (∫ t, f t ∂positiveOrthant _) = 1 from gamma_mass _,
    one_mul]
  exact (Double.cubePair_integral hne unitProduct_int).trans integral_product_log

theorem f8m_eval (hkp : k ≤ p) (hpn : p ≤ n) (x : ℝ)
    (h : rowSite .f8m k p i) :
    RowResult .f8m x i (3 * LadderBox.Sector.zetaNat 3 / 4) :=
  row_unit_eval (row_distinct hkp hpn h) fun _ => ⟨rfl,rfl,rfl⟩

theorem f8a_eval (hkp : k ≤ p) (hpn : p ≤ n) (x : ℝ)
    (h : rowSite .f8a k p i) :
    RowResult .f8a x i (3 * LadderBox.Sector.zetaNat 3 / 4) :=
  row_unit_eval (row_distinct hkp hpn h) fun _ => ⟨rfl,rfl,rfl⟩

theorem f8b_eval (hkp : k ≤ p) (hpn : p ≤ n) (x : ℝ)
    (h : rowSite .f8b k p i) :
    RowResult .f8b x i (3 * LadderBox.Sector.zetaNat 3 / 4) :=
  row_unit_eval (row_distinct hkp hpn h) fun _ => ⟨rfl,rfl,rfl⟩

end LadderBox.OrderedGaps
end
