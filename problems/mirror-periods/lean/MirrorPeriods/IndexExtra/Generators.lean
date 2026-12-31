module

public import MirrorPeriods.IndexExtra.Diagonal

/-!
# Loop, sign and grading generators and their exact characters
-/

@[expose] public section
namespace MirrorPeriods.Index

variable {n : ℕ} {z : ℂˣ}

/-- A root of the loop determinant propagates around the loop. -/
theorem loop_preserves (hz : z^(loopDegree n * mPrime n) = 1) :
    Preserves (n := n) (1, fun i => z ^ powerAt i) := by
  refine ⟨one_zpow _, ?_⟩
  intro i
  change (z^powerAt i)^beta i * z^powerAt (arrowTarget i) = 1
  rw [← zpow_mul', ← zpow_add, power_equation]
  split <;> simp [hz]

theorem grade_preserves (hz : z^loopDegree n = 1) :
    Preserves (n := n) (z^U n, fun i => z ^ weightAt i) := by
  constructor
  · exact (zpow_mul' z (multiplier n) (U n)).symm.trans hz
  intro i
  change (z^weightAt i)^beta i * z^weightAt (arrowTarget i) = 1
  rw [← zpow_mul', ← zpow_add, weight_equation, hz]

noncomputable def loopGen (n : ℕ) : Diagonal n := ⟨_, loop_preserves (zeta_self _)⟩

noncomputable def gradeGen (n : ℕ) : Diagonal n := ⟨_, grade_preserves (zeta_self _)⟩

noncomputable def signGen (n : ℕ) : Diagonal n :=
  ⟨(zeta (multiplier n), fun _ => 1), zeta_self _, fun _ => by simp⟩

theorem coe_square_zpow (g : Diagonal n) (r : ℤ) : (g^r).val.1 = g.val.1^r := by
  rfl

theorem coe_body_zpow (g : Diagonal n) (i : Position n) (r : ℤ) :
    (g^r).val.2 i = g.val.2 i^r := rfl

theorem loopGen_first (n : ℕ) :
    (loopGen n).val.2 (firstSlot n) = zeta (loopDegree n * mPrime n) := by
  simp [loopGen, power_first]

theorem gradeGen_first (n : ℕ) :
    (gradeGen n).val.2 (firstSlot n) = zeta (loopDegree n) ^ (loopDegree n-vPrime n) := rfl

theorem gradeGen_last (n : ℕ) :
    (gradeGen n).val.2 (finalSlot n) = zeta (loopDegree n) := by
  simp [gradeGen, weight_last]

theorem gradeGen_square (n : ℕ) : (gradeGen n).val.1 = zeta (multiplier n) := by
  change zeta (multiplier n * U n) ^ U n = _
  rw [mul_comm, zeta_reduce (U_pos _).ne']

theorem grade_det (n : ℕ) : detChar n (gradeGen n) = 1 := by
  change zeta (loopDegree n) ^ U n * ∏ i : Position n, zeta (loopDegree n) ^ weightAt i = 1
  rw [prod_powers, weight_sum, ← zpow_add, ← two_mul]
  rcases row_cases n with hr | hr
  · have hd : loopDegree n = U n := by simp [loopDegree,multiplier,hr,odd]
    rw [hd,zpow_mul',zeta_self,one_zpow]
  have hd : loopDegree n = 2*U n := by simp [loopDegree,multiplier,hr,even]
  rw [← hd,zeta_self]

theorem sign_det (n : ℕ) : detChar n (signGen n) = zeta (multiplier n) := by
  rw [det_formula]
  simp [signGen]

theorem loop_det (n : ℕ) : detChar n (loopGen n) = phaseUnit (root n) := by
  rw [det_formula, loopGen_first]
  change 1 * zeta (loopDegree n*mPrime n) ^ (U n * E n) = phaseUnit (root n)
  rw [one_mul,loopDegree,zpow_mul,mul_comm (multiplier n),mul_assoc,zeta_reduce (U_pos _).ne',
    zeta_zpow]
  simp [root]

theorem square_sign (n : ℕ) : (signGen n).val.1 = zeta (multiplier n) := rfl
theorem square_loop (n : ℕ) : (loopGen n).val.1 = 1 := rfl
theorem body_sign (i : Position n) : (signGen n).val.2 i = 1 := rfl

theorem diagonal_generators (hn : 2 ≤ n) (g : Diagonal n) :
    ∃ a b : ℤ, g = loopGen n ^ a * signGen n ^ b := by
  have hg : Preserves g.val := g.property
  obtain ⟨b,hb⟩ := zeta_surjective (multiplier_pos n).ne' hg.1
  obtain ⟨a,ha⟩ := zeta_surjective (mul_pos (degree_pos n) (defect_bound n hn).1).ne' hg.order
  refine ⟨a,b,diag_ext ?_ ?_⟩
  · simp only [Subgroup.coe_mul,Prod.fst_mul,coe_square_zpow,square_loop,square_sign,one_zpow,
      one_mul,hb]
  simp only [Subgroup.coe_mul,Prod.snd_mul,Pi.mul_apply,coe_body_zpow,loopGen_first,
    body_sign,one_zpow,mul_one,ha]

theorem grade_in_generators (hn : 2 ≤ n) :
    gradeGen n = loopGen n ^ (mPrime n*(loopDegree n-vPrime n)) * signGen n := by
  apply diag_ext
  · simp [gradeGen_square, square_loop, square_sign]
  simp only [Subgroup.coe_mul, Prod.snd_mul, Pi.mul_apply, coe_body_zpow, gradeGen_first,
    loopGen_first, body_sign, mul_one]
  rw [zpow_mul, mul_comm (loopDegree n), zeta_reduce (defect_bound n hn).1.ne']

end MirrorPeriods.Index
