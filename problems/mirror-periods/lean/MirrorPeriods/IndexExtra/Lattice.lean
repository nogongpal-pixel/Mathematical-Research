module

public import MirrorPeriods.IndexExtra.ExponentMatrix

/-!
# Integral lifts and the determinant pairing with the mirror charges
-/

@[expose] public section
namespace MirrorPeriods.Index

open Matrix Finset

variable {n : ℕ}

/-- A diagonal symmetry has a rational phase vector M⁻¹u. -/
noncomputable def lattice (u : Coord n → ℤ) : Coord n → ℚ :=
  (exponentMatrix n)⁻¹.mulVec (fun i => u i)

noncomputable def phases (v : Coord n → ℚ) : Coord n → ℂˣ :=
  fun i => phaseUnit (v i)

theorem lattice_equation (u : Coord n → ℤ) :
    (exponentMatrix n).mulVec (lattice u) = fun j => (u j:ℚ) := by
  rw [lattice,mulVec_mulVec,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp
    (exponent_unit n)),one_mulVec]

theorem phase_row (v : Coord n → ℚ) (j : Coord n) :
    scalarAt (phases v) j = phaseUnit ((exponentMatrix n).mulVec v j) := by
  rcases j with s|i
  · rw [exponent_square,scalarAt,phases,two_mul,phaseUnit_add,sq]
  rw [exponent_loop,scalarAt,phaseUnit_add,phases,phaseUnit_zpow]
  rfl

theorem phase_stabilizer (v : Coord n → ℚ) :
    Homogeneous (phases v) 1 ↔ ∃ u : Coord n → ℤ, v = lattice u := by
  constructor
  · intro h
    have hs (j : Coord n) := (phaseUnit_one _).mp ((phase_row v j).symm.trans (h j))
    obtain ⟨u,hu⟩ := Classical.axiomOfChoice hs
    refine ⟨u,?_⟩
    apply mulVec_injective_iff_isUnit.mpr (exponent_unit n)
    rw [lattice_equation]; exact funext hu
  rintro ⟨u,rfl⟩ j
  rw [phase_row,lattice_equation,phaseUnit_one]
  exact ⟨u j,rfl⟩

theorem rational_factor (hn : 2 ≤ n) (g : Diagonal n) (j : Coord n) :
    ∃ v : ℚ, actionFactor g.val j = phaseUnit v := by
  have hg : Preserves g.val := g.property
  rcases j with s|i
  · obtain ⟨a,ha⟩ := zeta_surjective (multiplier_pos n).ne' hg.1
    exact ⟨_,ha.trans (zeta_zpow _ _)⟩
  have h := hg.order
  have hp : g.val.2 i ^ (loopDegree n * mPrime n) = 1 := by
    rw [hg.formula i,← zpow_mul,zpow_mul',h,one_zpow]
  obtain ⟨a,ha⟩ := zeta_surjective (mul_pos (degree_pos n) (defect_bound n hn).1).ne' hp
  exact ⟨_,ha.trans (zeta_zpow _ _)⟩

theorem integer_lift (hn : 2 ≤ n) (g : Diagonal n) :
    ∃ u : Coord n → ℤ, representation n g = phases (lattice u) := by
  obtain ⟨v,hv⟩ := Classical.axiomOfChoice (rational_factor hn g)
  have he : representation n g = phases v := funext hv
  have hh : Homogeneous (phases v) 1 := by rw [← he]; exact diag_homogeneous g
  obtain ⟨u,rfl⟩ := (phase_stabilizer v).mp hh
  exact ⟨u,he⟩

theorem every_lift (u : Coord n → ℤ) : phases (lattice u) ∈ (representation n).range := by
  have hh := (phase_stabilizer (lattice u)).mpr ⟨u,rfl⟩
  rw [representation_range]
  simpa using hh.potential

theorem phase_product {ι : Type} (v : ι → ℚ) (s : Finset ι) :
    ∏ i ∈ s, phaseUnit (v i) = phaseUnit (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty,sum_empty]
    exact ((phaseUnit_one _).mpr ⟨0,by simp⟩).symm
  | insert i s hi ih => simp [hi,ih,phaseUnit_add]

theorem charge_pairing (hn : 2 ≤ n) (u : Coord n → ℤ) :
    ∑ i, lattice u i = mirrorAt ⬝ᵥ (fun j => (u j:ℚ)) := by
  rw [← lattice_equation u,dotProduct_mulVec,← mulVec_transpose,mirror_system hn,one_dotProduct]

/-- Matrix formula of the character proof: exp(2πi qᵀu) for every integral lift. -/
theorem determinant_pairing (hn : 2 ≤ n) (g : Diagonal n) (u : Coord n → ℤ)
    (hu : representation n g = phases (lattice u)) :
    chi n (project n g) = phaseUnit (mirrorAt ⬝ᵥ fun j => (u j:ℚ)) := by
  rw [chi_project, ← factor_prod, ← charge_pairing hn u]
  change ∏ j, representation n g j = _
  rw [hu]
  exact phase_product _ _

theorem same_phase (x y : ℚ) :
    phaseUnit x = phaseUnit y ↔ ∃ k : ℤ, x-y = k := by
  rw [← phaseUnit_one]
  have h := phaseUnit_add (x-y) y
  rw [sub_add_cancel] at h
  rw [h]
  exact mul_eq_right

theorem lifts_mod_integers (u v : Coord n → ℤ) :
    phases (lattice u) = phases (lattice v) ↔
      ∀ i, ∃ k : ℤ, lattice u i - lattice v i = k := by
  rw [funext_iff]; exact forall_congr' (fun _ => same_phase _ _)

end MirrorPeriods.Index
