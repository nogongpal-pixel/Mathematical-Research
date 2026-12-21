import LadderBox.SmoothCurrent

/-! Exact absolute determinant of the full derivative of the inverse change. -/
noncomputable section
namespace LadderBox.Ordered
open Matrix Finset
open scoped Matrix ContDiff
variable {n : ℕ} {a b c r h A B : V n} {d τ : ℝ}

theorem first_jac (hp : (A,B,h,τ) ∈ region n) :
    |jac first (A,B,h,τ)| = |∏ i, recovered A B h τ i ^ 2 * h i| := by
  have hu := (first_smooth hp).differentiableAt (by simp)
  have hj : jac first (A,B,h,τ) = jac (fun u => recovered u B h τ) A :=
    jac_upper (f := fun p : P n => (first p).1) hu.fst
  have hd := recovered_deriv (A := A) (B := B) (h := h) (τ := τ)
    (fun i => (potential_pos hp.1.2 hp.2.1.2 hp.2.2.1 hp.2.2.2 i).ne')
  have hdet : (chainSum (n+1)).det = 1 := by
    have he := congrArg Matrix.det (chainDiff_mul_sum (n+1))
    simpa [det_mul, chainDiff_det] using he
  have hc (M N : Mat n) : ((op M).comp (op N)).det = M.det * N.det := by
    rw [← op_det M, ← op_det N]
    exact LinearMap.det_comp _ _
  rw [hj, jac, hd.fderiv, hc, det_neg, det_diagonal, det_mul, hdet, det_diagonal, prod_mul_distrib]
  simp [abs_mul, recovered, inv_pow]

theorem scalar_jac (d τ : ℝ) : jac (fun t => t / d) τ = d⁻¹ := by
  have hd := (hasFDerivAt_id (𝕜 := ℝ) τ).mul_const d⁻¹
  simp only [div_eq_mul_inv]
  unfold jac
  have he : HasFDerivAt (fun t => t * d⁻¹) _ τ := hd
  rw [he.fderiv]
  change LinearMap.det _ = _
  rw [LinearMap.det_ring]
  simp

theorem second_jac (hr : ∀ i, 0 < r i) (hh : ∀ i, 0 < h i) (B : V n) (τ : ℝ) :
    |jac second (r,B,h,τ)| =
      |(∏ i, (r i)⁻¹) * (r (Fin.last n))⁻¹ * ∏ i, (h i ^ 2 * prev r i * r i)⁻¹| := by
  have hu := (second_smooth (p := (r,B,h,τ)) hr hh).differentiableAt (by simp)
  let g := fun v => gap v / r
  let u := fun z => recoverEdges z r
  let v := fun t : ℝ => t / r (Fin.last n)
  have hj : jac second (r,B,h,τ) = jac (Prod.map g (Prod.map u v)) (B,h,τ) :=
    jac_lower (f := fun p : P n => (second p).2) hu.snd
  have hg : DifferentiableAt ℝ g B := (gap_div_deriv r B).differentiableAt
  have ht : DifferentiableAt ℝ u h := (edge_deriv hr hh).differentiableAt
  have hv : DifferentiableAt ℝ v τ := by unfold v; fun_prop
  have hw : DifferentiableAt ℝ (Prod.map u v) (h,τ) :=
    (HasFDerivAt.prodMap (h,τ) ht.hasFDerivAt hv.hasFDerivAt).differentiableAt
  rw [hj, jac_prod hg hw, jac_prod ht hv]
  unfold g u v
  rw [scalar_jac, jac, jac, (gap_div_deriv r B).fderiv, (edge_deriv hr hh).fderiv,
    op_det, op_det, det_mul, det_transpose, chainDiff_det, det_neg, det_diagonal, det_diagonal]
  simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, mul_one]
  ac_rfl

theorem third_jac (hr : ∀ i, 0 < r i) (hs : Q a b c d *ᵥ r = Pi.single 0 (c 0)) :
    |jac third (r,b,c,d)| = |(Q a b c d).det / (∏ i, r i)| := by
  have hu := (third_smooth (p := (r,b,c,d)) hr).differentiableAt (by simp)
  have hj : jac third (r,b,c,d) = jac (fun v => solveA v b c d) r :=
    jac_upper (f := fun p : P n => (third p).1) hu.fst
  rw [hj, jac, (solveA_deriv (fun i => (hr i).ne') hs).fderiv, op_det, det_neg, det_mul,
    det_diagonal, prod_inv_distrib]
  simp [abs_mul, div_eq_mul_inv, mul_comm]


def chainMatrix (p : P n) : Mat n := Q p.1 p.2.1 p.2.2.1 p.2.2.2

theorem decode_jac {p : P n} (hp : p ∈ region n) :
    |jac decode p| = (chainMatrix (decode p)).det ^ 2 := by
  let r := (first p).1
  have hr : ∀ i, 0 < r i :=
    recovered_pos hp.1.2 hp.2.1.2 hp.2.2.1 hp.2.2.2
  have h1 := (first_smooth hp).differentiableAt (by simp)
  have h2 := (second_smooth (p := first p) hr hp.2.2.1).differentiableAt (by simp)
  have h3 := (third_smooth (p := second (first p)) hr).differentiableAt (by simp)
  have hd : jac decode p = jac third (second (first p)) *
      (jac second (first p) * jac first p) := by
    have he : jac decode p = jac (third ∘ second ∘ first) p :=
      congrArg ContinuousLinearMap.det (decode_local hp).fderiv_eq
    rw [he, jac_comp (h2.comp p h1) h3, jac_comp h1 h2]
    rfl
  have hs : chainMatrix (decode p) *ᵥ r = Pi.single 0 ((decode p).2.2.1 0) :=
    recovered_load hp.1.2 hp.2.1.2 hp.2.2.1 hp.2.2.2
  have heq : diagonal r * chainMatrix (decode p) * diagonal r = chainLaplacian p.2.2.1 := by
    have he := factor_voltage (a := (decode p).1) (b := (decode p).2.1)
      (c := (decode p).2.2.1) (d := (decode p).2.2.2) hs
    have hcancel : resistance (decode p).2.2.1 r = p.2.2.1 := edge_cancel hp.2.2.1 hr
    rw [hcancel] at he
    exact he
  have hj := chain_jacobian_product (fun i => (hr i).ne')
    (fun i => (hp.2.2.1 i).ne') heq
  have hthird : |jac third (second (first p))| =
      |(chainMatrix (decode p)).det / ∏ i, r i| :=
    third_jac (a := (decode p).1) (b := (decode p).2.1)
      (c := (decode p).2.2.1) (d := (decode p).2.2.2) hr hs
  have hsecond := second_jac hr hp.2.2.1 p.2.1 p.2.2.2
  have hfirst := first_jac (A := p.1) (B := p.2.1) (h := p.2.2.1) (τ := p.2.2.2) hp
  rw [hd, ← mul_assoc, abs_mul, abs_mul, hthird]
  change _ * |jac second (r,p.2.1,p.2.2.1,p.2.2.2)| *
    |jac first (p.1,p.2.1,p.2.2.1,p.2.2.2)| = _
  rw [hsecond, hfirst, ← abs_mul, ← abs_mul]
  exact (congrArg abs hj).trans (abs_of_nonneg (sq_nonneg _))

/-- The full derivative exists in the strict sense. -/
theorem decode_strict {p : P n} (hp : p ∈ region n) :
    HasStrictFDerivAt decode (fderiv ℝ decode p) p :=
  (decode_smooth hp).hasStrictFDerivAt (by simp)

end LadderBox.Ordered
