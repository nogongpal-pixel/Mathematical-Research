module

public import MirrorPeriods.IndexExtra.LinearOrders
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The weighted projective diagonal group and its two cyclic factors
-/

@[expose] public section
namespace MirrorPeriods.Index

variable {n : ℕ}

abbrev Toric (n : ℕ) := Diagonal n ⧸ Subgroup.zpowers (gradeGen n)

noncomputable def project (n : ℕ) : Diagonal n →* Toric n :=
  QuotientGroup.mk' (Subgroup.zpowers (gradeGen n))

theorem project_trivial (g : Diagonal n) :
    project n g = 1 ↔ IsScaling g :=
  (QuotientGroup.eq_one_iff g).trans (scaling_iff g).symm

theorem grade_kernel (n : ℕ) : Subgroup.zpowers (gradeGen n) ≤ (detChar n).ker := by
  exact Subgroup.zpowers_le.mpr (MonoidHom.mem_ker.mpr (grade_det n))

/-- The actual determinant of a linear representative, independent of grading. -/
noncomputable def chi (n : ℕ) : Toric n →* ℂˣ :=
  QuotientGroup.lift _ (detChar n) (grade_kernel n)

theorem chi_project (g : Diagonal n) : chi n (project n g) = detChar n g := rfl

theorem project_grade (n : ℕ) : project n (gradeGen n) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers _)

noncomputable def projectLoop (n : ℕ) : Toric n := project n (loopGen n)
noncomputable def projectSign (n : ℕ) : Toric n := project n (signGen n)

/-- The cyclic subgroup used in the quotient. -/
noncomputable def restrictedGen (n : ℕ) : Toric n := projectLoop n ^ multiplier n
noncomputable def restricted (n : ℕ) := Subgroup.zpowers (restrictedGen n)

theorem chi_loop (n : ℕ) : chi n (projectLoop n) = phaseUnit (root n) := loop_det n

theorem chi_sign (n : ℕ) : chi n (projectSign n) = zeta (multiplier n) := sign_det n

theorem chi_restricted (n : ℕ) : chi n (restrictedGen n) = zeta (mPrime n)^E n := by
  rw [restrictedGen, map_zpow, chi_loop,root,phaseUnit_zpow,zeta_zpow]
  congr 1
  have hη : (multiplier n:ℚ) ≠ 0 := by exact_mod_cast (multiplier_pos n).ne'
  rw [← mul_div_assoc,mul_div_mul_left _ _ hη]

theorem sign_order (n : ℕ) (k : ℤ) : projectSign n ^ k = 1 ↔ multiplier n ∣ k := by
  constructor
  · intro h
    rw [← zeta_zpow_iff (multiplier_pos n).ne',← chi_sign,← map_zpow,h]
    exact map_one _
  intro h
  rw [projectSign,← map_zpow (project n) (signGen n) k,(signGen_order n k).mpr h,map_one]

theorem projectLoop_power (hn : 2 ≤ n) :
    projectLoop n ^ mPrime n = projectSign n ^ (-beforeLast n) := by
  rw [projectLoop,← map_zpow (project n) (loopGen n),loopGen_power hn,map_zpow (project n),map_div,project_grade,
    one_div,inv_zpow,zpow_neg (projectSign n)]
  rfl

theorem restricted_annihilator (hn : 2 ≤ n) : restrictedGen n ^ mPrime n = 1 := by
  rw [restrictedGen,← zpow_mul (projectLoop n),zpow_mul' (projectLoop n),
    projectLoop_power hn,← zpow_mul (projectSign n),sign_order]
  exact dvd_mul_left _ _

theorem restricted_order (hn : 2 ≤ n) (k : ℤ) : restrictedGen n ^ k = 1 ↔ mPrime n ∣ k := by
  constructor
  swap
  · rintro ⟨u,rfl⟩
    rw [zpow_mul (restrictedGen n), restricted_annihilator hn, one_zpow]
  rw [restrictedGen,projectLoop,← zpow_mul (project n (loopGen n)),← map_zpow (project n) (loopGen n)]
  intro h
  obtain ⟨r,hr⟩ := Subgroup.mem_zpowers_iff.mp ((QuotientGroup.eq_one_iff _).mp h)
  have hp := congrArg (fun g : Diagonal n => g.val.2 (firstSlot n)) hr
  rw [coe_body_zpow,coe_body_zpow,gradeGen_first,loopGen_first] at hp
  apply cancel_multiplier
  apply Int.dvd_of_mul_dvd_mul_left (degree_pos n).ne'
  rw [← zeta_zpow_iff (mul_pos (degree_pos n) (defect_bound n hn).1).ne',
    zpow_mul',← hp]
  rw [← zpow_mul,← zpow_mul,← mul_assoc,zpow_mul',zeta_self,one_zpow]

theorem projectLoop_split (hn : 2 ≤ n) :
    ∃ r : ℤ, projectLoop n = restrictedGen n ^ r * projectSign n ^ (-beforeLast n) := by
  obtain ⟨r,hr⟩ := m_bezout n
  refine ⟨r, ?_⟩
  rw [← projectLoop_power hn,restrictedGen,← zpow_mul (projectLoop n),
    ← zpow_add (projectLoop n),add_comm,← hr]
  exact (zpow_one _).symm

theorem projective_generators (hn : 2 ≤ n) (x : Toric n) :
    ∃ a b : ℤ, x = restrictedGen n ^ a * projectSign n ^ b := by
  have hs : Function.Surjective (project n) := QuotientGroup.mk'_surjective _
  obtain ⟨g,rfl⟩ := hs x
  obtain ⟨a,b,rfl⟩ := diagonal_generators hn g
  obtain ⟨r,hr⟩ := projectLoop_split hn
  refine ⟨r*a,(-beforeLast n)*a+b,?_⟩
  rw [map_mul, map_zpow (project n), map_zpow (project n)]
  change projectLoop n^a * projectSign n^b = _
  rw [hr,mul_zpow (restrictedGen n ^ r),← zpow_mul (restrictedGen n),
    ← zpow_mul (projectSign n),zpow_add (projectSign n)]
  exact mul_assoc (restrictedGen n ^ (r*a)) (projectSign n ^ (-beforeLast n*a))
    (projectSign n ^ b)

theorem projective_kernel (hn : 2 ≤ n) (a b : ℤ) :
    restrictedGen n ^ a * projectSign n ^ b = 1 ↔ mPrime n ∣ a ∧ multiplier n ∣ b := by
  constructor
  swap
  · rintro ⟨ha,hb⟩
    rw [(restricted_order hn _).mpr ha, (sign_order n _).mpr hb, mul_one (1:Toric n)]
  intro h
  have hη := congrArg (fun z : Toric n => z ^ multiplier n) h
  rw [mul_zpow (restrictedGen n^a), one_zpow (α := Toric n), ← zpow_mul (projectSign n),
    (sign_order n _).mpr (dvd_mul_left _ _), mul_one ((restrictedGen n^a)^multiplier n), ← zpow_mul (restrictedGen n),
    mul_comm a] at hη
  have hm := cancel_multiplier ((restricted_order hn _).mp hη)
  rw [(restricted_order hn _).mpr hm, one_mul (projectSign n ^ b)] at h
  exact ⟨hm,(sign_order n _).mp h⟩

end MirrorPeriods.Index
