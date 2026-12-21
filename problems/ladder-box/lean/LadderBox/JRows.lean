import LadderBox.GammaTriple
import LadderBox.CubePair
import LadderBox.RowValue

/-! # Three-exponential rows in the two-gap table -/
noncomputable section
namespace LadderBox.Obs
open Real MeasureTheory Finset

variable {κ ι : Type*} [Fintype κ] [Fintype ι]
  {a b c : κ} {j l : ι} {x y : ℝ}

def cubeJ (a b c : κ) (j l : ι) (x y : ℝ)
    (w : (κ → ℝ) × (ι → ℝ)) :=
  (∏ i, exp (-w.1 i)) * log (1 + y*w.2 j*w.2 l*w.1 c / (w.1 a + x*w.2 j*w.1 b)) /
    (w.2 j*w.2 l)

omit [Fintype ι] in
private theorem conditionJ (hab : a ≠ b) (hcb : c ≠ b) (hca : c ≠ a)
    (hx : 0 < x) (hy : 0 < y) (z : ι → ℝ) (hj : 0 < z j) (hl : 0 < z l) :
    Integrable (fun t => cubeJ a b c j l x y (t,z)) (positiveOrthant κ) ∧
    (∫ t, cubeJ a b c j l x y (t,z) ∂positiveOrthant κ) =
      obsJ (x*z j) (y*z j*z l) / (z j * z l) := by
  have h := gamma_triple hab hcb hca (mul_pos hx hj) (mul_pos (mul_pos hy hj) hl)
  simp only [cubeJ]
  exact ⟨h.1.div_const (z j * z l), by rw [integral_div, h.2]⟩

theorem cubeJ_integral (hab : a ≠ b) (hcb : c ≠ b) (hca : c ≠ a)
    (hjl : j ≠ l) (hx : 0 < x) (hy : 0 < y) :
    Integrable (cubeJ a b c j l x y) (ladderMeasure κ ι) ∧
    (∫ w, cubeJ a b c j l x y w ∂ladderMeasure κ ι) = J x y := by
  have hm : Measurable (cubeJ a b c j l x y) := by unfold cubeJ; fun_prop
  have hc := conditionJ (j := j) (l := l) hab hcb hca hx hy
  have hj := jointJ hx hy
  have hi : Integrable (cubeJ a b c j l x y) (ladderMeasure κ ι) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr
      ⟨(ae_unitCube ι).mono (fun z hz => (hc z (hz j).1 (hz l).1).1), ?_⟩
    refine ((Double.cubePair_preserving hjl).integrable_comp_of_integrable hj).congr ?_
    filter_upwards [ae_unitCube ι] with z hz
    refine (hc z (hz j).1 (hz l).1).2.symm.trans (integral_congr_ae ?_)
    filter_upwards [ae_positiveOrthant κ] with t ht
    have h₁ := (hz j).1
    have h₂ := (hz l).1
    exact (norm_of_nonneg (show 0 ≤ cubeJ a b c j l x y (t,z) from
      div_nonneg (mul_nonneg (prod_nonneg fun i _ => (exp_pos _).le)
        (log_nonneg (le_add_of_nonneg_right (div_pos
          (mul_pos (mul_pos (mul_pos hy h₁) h₂) (ht c))
          (add_pos (ht a) (mul_pos (mul_pos hx h₁) (ht b)))).le)))
        (mul_pos h₁ h₂).le)).symm
  refine ⟨hi, (integral_prod_symm _ hi).trans ?_⟩
  exact (integral_congr_ae ((ae_unitCube ι).mono fun z hz => (hc z (hz j).1 (hz l).1).2)).trans
    ((Double.cubePair_integral hjl hj).trans (integral_prod _ hj))

end LadderBox.Obs


namespace LadderBox.OrderedGaps
open Real MeasureTheory Obs

variable {n k p : ℕ} {i : Fin n} {x : ℝ}

private theorem log_expansion {a b u v w s t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v)
    (hw : 0 < w) (hs : 0 < s) (ht : 0 < t) :
    log (1 + s * (a*v/u) + b*w/u * (s*t)) - log (1 + s * (a*v/u)) =
      log (1 + b*s*t*w/(u + a*s*v)) := by
  rw [← log_div (by positivity) (by positivity)]
  congr 1
  field_simp

private theorem row_evaluation {r : PairRow} {a b c : Option (Fin n)} {d e : ℝ}
    (hkp : k ≤ p) (hpn : p ≤ n) (hr : rowSite r k p i)
    (hab : a ≠ b) (hcb : c ≠ b) (hca : c ≠ a) (hd : 0 < d) (he : 0 < e)
    (hf : ∀ t : Option (Fin n) → ℝ,
      rowA r x t i = d * t b / t a ∧ rowB r x t i = 0 ∧ rowC r x t i = e * t c / t a) :
    Integrable (rowKernel r x i) (ladderMeasure (Option (Fin n)) (Gap n)) ∧
      rowValue r x i = J d e := by
  have h := cubeJ_integral hab hcb hca (row_distinct hkp hpn hr) hd he
  have hc : rowKernel r x i =ᵐ[ladderMeasure (Option (Fin n)) (Gap n)]
      cubeJ a b c (rowLeft r i) (rowRight r i) d e := by
    filter_upwards [ae_ladderMeasure _ _] with z hz
    obtain ⟨hA,hB,hC⟩ := hf z.1
    simp only [rowKernel, rowLog, hA, hB, hC, mul_zero, add_zero, log_one, sub_zero,
      log_expansion hd he (hz.1 a) (hz.1 b) (hz.1 c)
        (hz.2 (rowLeft r i)).1 (hz.2 (rowRight r i)).1, cubeJ]
    ring
  exact ⟨h.1.congr hc.symm, (integral_congr_ae hc).trans h.2⟩


theorem row_f1bF (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x) (h : rowSite .f1bF k p i) :
    Integrable (rowKernel .f1bF x i) (ladderMeasure (Option (Fin n)) (Gap n)) ∧
      rowValue .f1bF x i = J x x := by
  refine row_evaluation (a := none) (b := some i) (c := some (previousSite i))
    hkp hpn h (by simp) ?_ (by simp) hx hx (fun _ => by simp [rowA, rowB, rowC])
  simp [rowSite] at h
  simp [previousSite, Fin.ext_iff]
  omega

theorem row_f1bT (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x) (h : rowSite .f1bT k p i) :
    Integrable (rowKernel .f1bT x i) (ladderMeasure (Option (Fin n)) (Gap n)) ∧
      rowValue .f1bT x i = J x x := by
  refine row_evaluation (a := none) (b := some i) (c := some (previousSite i))
    hkp hpn h (by simp) ?_ (by simp) hx hx (fun _ => by simp [rowA, rowB, rowC])
  simp [rowSite] at h
  simp [previousSite, Fin.ext_iff]
  omega

theorem row_f4 (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x) (h : rowSite .f4 k p i) :
    Integrable (rowKernel .f4 x i) (ladderMeasure (Option (Fin n)) (Gap n)) ∧
      rowValue .f4 x i = J x⁻¹ 1 := by
  refine row_evaluation (a := some i) (b := none) (c := some (previousSite i))
    hkp hpn h (by simp) (by simp) ?_ (inv_pos.mpr hx) one_pos
    (fun _ => by simp [rowA, rowB, rowC, div_mul_eq_div_div, inv_mul_eq_div])
  simp [rowSite] at h
  simp [previousSite, Fin.ext_iff]
  omega

theorem row_f6 (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x) (h : rowSite .f6 k p i) :
    Integrable (rowKernel .f6 x i) (ladderMeasure (Option (Fin n)) (Gap n)) ∧
      rowValue .f6 x i = J 1 x⁻¹ := by
  refine row_evaluation (a := some i) (b := some (previousSite i)) (c := none)
    hkp hpn h ?_ (by simp) (by simp) one_pos (inv_pos.mpr hx)
    (fun _ => by simp [rowA, rowB, rowC, div_mul_eq_div_div, inv_mul_eq_div])
  simp [rowSite] at h
  simp [previousSite, Fin.ext_iff]
  omega

theorem row_f7 (hkp : k ≤ p) (hpn : p ≤ n) (_hx : 0 < x) (h : rowSite .f7 k p i) :
    Integrable (rowKernel .f7 x i) (ladderMeasure (Option (Fin n)) (Gap n)) ∧
      rowValue .f7 x i = J 1 1 := by
  simp only [rowSite] at h
  refine row_evaluation (a := some i) (b := some (previousSite i))
    (c := some (previousSite (previousSite i))) hkp hpn h ?_ ?_ ?_ one_pos one_pos
    (fun _ => by simp [rowA, rowB, rowC])
  all_goals
    simp [previousSite, Fin.ext_iff]
    omega

end LadderBox.OrderedGaps
end
