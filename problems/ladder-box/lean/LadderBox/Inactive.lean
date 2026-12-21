import LadderBox.ActiveDomination

/-!
# Elimination of inactive gaps on the unit cube

Split the cube at a finite active support by a measure-preserving equivalence.
The inactive factors then integrate separately, including when either part
of the partition is empty.
-/

namespace LadderBox

open MeasureTheory Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem inactive_factorization (S : Finset ι) (f : (ι → ℝ) → ℂ)
    (hf : ∀ y z, (∀ j ∈ S, y j = z j) → f y = f z)
    (d : ι → ℝ → ℂ)
    (hd : ∀ j ∉ S, (∫ u in Set.Ioo (0 : ℝ) 1, d j u) = 1) :
    (∫ y, f y * ∏ j ∈ univ \ S, d j (y j) ∂unitCube ι) =
      ∫ a, f (fun j => if h : j ∈ S then a ⟨j, h⟩ else 0) ∂unitCube {j // j ∈ S} :=
  let F : ({j // j ∈ S} → ℝ) → ℂ := fun a =>
    f (fun j => if h : j ∈ S then a ⟨j, h⟩ else 0)
  let D : ({j // j ∉ S} → ℝ) → ℂ := fun b => ∏ j, d j.val (b j)
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (fun j => j ∈ S)
  have hpres : MeasurePreserving e (unitCube ι)
      ((unitCube {j // j ∈ S}).prod (unitCube {j // j ∉ S})) :=
    by
      convert measurePreserving_piEquivPiSubtypeProd (fun _ : ι =>
        volume.restrict (Set.Ioo (0 : ℝ) 1)) (fun j => j ∈ S) using 1
      unfold unitCube
      congr 2
      exact Subsingleton.elim _ _
  have hF : ∀ y, f y = F (e y).1 :=
    fun y => hf _ _ fun j hj => by simp [e, MeasurableEquiv.piEquivPiSubtypeProd_apply, hj]
  have hD : ∀ y, (∏ j ∈ univ \ S, d j (y j)) = D (e y).2 :=
    fun y => prod_subtype (p := fun j => j ∉ S) _ (by simp) (fun j => d j (y j))
  have hn : (∫ b, D b ∂unitCube {j // j ∉ S}) = 1 :=
    (integral_fintype_prod_eq_prod (E := fun _ : {j // j ∉ S} => ℝ)
      (fun j => d j.val) (μ := fun _ => volume.restrict (Set.Ioo (0 : ℝ) 1))).trans
        (prod_eq_one fun j _ => hd j.val j.property)
  calc
    _ = ∫ y, F (e y).1 * D (e y).2 ∂unitCube ι :=
      integral_congr_ae (Filter.Eventually.of_forall fun y => congrArg₂ (· * ·) (hF y) (hD y))
    _ = ∫ w, F w.1 * D w.2 ∂(unitCube {j // j ∈ S}).prod (unitCube {j // j ∉ S}) :=
      hpres.integral_comp' (fun w => F w.1 * D w.2)
    _ = _ := by rw [integral_prod_mul, hn, mul_one]

/-- Integrate out arbitrary normalized factors on the complementary sites.
The second application of the factorization inserts the constant density 1. -/
theorem integral_inactive_eq (S : Finset ι) (f : (ι → ℝ) → ℂ)
    (hf : ∀ y z, (∀ j ∈ S, y j = z j) → f y = f z)
    (d : ι → ℝ → ℂ)
    (hd : ∀ j ∉ S, (∫ u in Set.Ioo (0 : ℝ) 1, d j u) = 1) :
    (∫ y, f y * ∏ j ∈ univ \ S, d j (y j) ∂unitCube ι) =
      ∫ y, f y ∂unitCube ι :=
  have h1 : (∫ _u in Set.Ioo (0 : ℝ) 1, (1 : ℂ)) = 1 := by
    simp [measureReal_def, Real.volume_Ioo]
  (inactive_factorization S f hf d hd).trans (by
    simpa using (inactive_factorization S f hf (fun _ _ => 1) (fun _ _ => h1)).symm)

/-- Normalization of the continued gap density on the positive real slice. -/
theorem integral_gap_density {a q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    (∫ u in Set.Ioo (0 : ℝ) 1, (a : ℂ) * q *
      Complex.exp (((a : ℂ) * q - 1) * (Real.log u : ℂ))) = 1 :=
  have hap := mul_pos ha hq
  have hlt : -1 < a * q - 1 := by linarith
  have hpow : (∫ u in Set.Ioo (0 : ℝ) 1, u ^ (a * q - 1)) = 1 / (a * q) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl hlt), sub_add_cancel, Real.one_rpow, Real.zero_rpow hap.ne', sub_zero]
  calc
    _ = ∫ u in Set.Ioo (0 : ℝ) 1, ((a * q * u ^ (a * q - 1) : ℝ) : ℂ) :=
      integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun u hu => by
        simp only [Real.rpow_def_of_pos hu.1, mul_comm (Real.log u),
          Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_sub, Complex.ofReal_one])
    _ = _ := by rw [integral_complex_ofReal, integral_const_mul, hpow, mul_one_div, div_self hap.ne',
      Complex.ofReal_one]

/-- Elimination for actual exponential gap densities in section 3. -/
theorem integral_inactive_gap (S : Finset ι) (f : (ι → ℝ) → ℂ)
    (hf : ∀ y z, (∀ j ∈ S, y j = z j) → f y = f z)
    (rate : ι → ℝ) {q : ℝ} (hq : 0 < q) (hr : ∀ j ∉ S, 0 < rate j) :
    (∫ y, f y * ∏ j ∈ univ \ S, ((rate j : ℂ) * q *
      Complex.exp (((rate j : ℂ) * q - 1) * (Real.log (y j) : ℂ))) ∂unitCube ι) =
      ∫ y, f y ∂unitCube ι :=
  integral_inactive_eq S f hf
    (fun j u => (rate j : ℂ) * q * Complex.exp (((rate j : ℂ) * q - 1) * (Real.log u : ℂ)))
    (fun j hj => integral_gap_density (hr j hj) hq)

/-- Reduce a full product of one-dimensional weights to the active
coordinates. No normalization is needed on active coordinates. -/
theorem integral_active_eq (S : Finset ι) (f : (ι → ℝ) → ℂ)
    (hf : ∀ y z, (∀ j ∈ S, y j = z j) → f y = f z)
    (d : ι → ℝ → ℂ)
    (hd : ∀ j ∉ S, (∫ u in Set.Ioo (0 : ℝ) 1, d j u) = 1) :
    (∫ y, f y * ∏ j, d j (y j) ∂unitCube ι) =
      ∫ y, f y * ∏ j ∈ S, d j (y j) ∂unitCube ι :=
  let F := fun y : ι → ℝ => f y * ∏ j ∈ S, d j (y j)
  have hF : ∀ y z, (∀ j ∈ S, y j = z j) → F y = F z := fun y z h =>
    congrArg₂ (· * ·) (hf y z h) (prod_congr rfl fun j hj => congrArg (d j) (h j hj))
  calc
    _ = ∫ y, F y * ∏ j ∈ univ \ S, d j (y j) ∂unitCube ι :=
      integral_congr_ae (Filter.Eventually.of_forall fun y => by
        rw [← prod_sdiff (subset_univ S), mul_comm (∏ j ∈ univ \ S, d j (y j)), ← mul_assoc])
    _ = _ := integral_inactive_eq S F hF d hd

/-- The full exponential gap law reduces to the product law on S. -/
theorem integral_active_gap (S : Finset ι) (f : (ι → ℝ) → ℂ)
    (hf : ∀ y z, (∀ j ∈ S, y j = z j) → f y = f z)
    (rate : ι → ℝ) {q : ℝ} (hq : 0 < q) (hr : ∀ j ∉ S, 0 < rate j) :
    (∫ y, f y * ∏ j, ((rate j : ℂ) * q *
      Complex.exp (((rate j : ℂ) * q - 1) * (Real.log (y j) : ℂ))) ∂unitCube ι) =
      ∫ y, f y * ∏ j ∈ S, ((rate j : ℂ) * q *
        Complex.exp (((rate j : ℂ) * q - 1) * (Real.log (y j) : ℂ))) ∂unitCube ι :=
  integral_active_eq S f hf
    (fun j u => (rate j : ℂ) * q * Complex.exp (((rate j : ℂ) * q - 1) * (Real.log u : ℂ)))
    (fun j hj => integral_gap_density (hr j hj) hq)

end LadderBox
