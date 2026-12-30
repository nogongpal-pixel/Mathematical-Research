import K3.Localization

/-! Reciprocity of the two limit potentials. It is enough to have one
reciprocal contact over each point. This produces common supports of the
two dual functions, so their difference is constant on the boundary. -/

open Posture
noncomputable section
namespace K3.Reciprocal
open Convergence K3.Localization

theorem pairing_comm (x y : Boundary) : pairing x y = pairing y x := by
  unfold pairing
  exact congrArg (2 * ·) (Finset.sum_congr rfl fun i _ => mul_comm _ _)

theorem pairing_abs (x y : Boundary) : |pairing x y| ≤ 2 := by
  have hp : 0 ≤ ∑ i, x i * y i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (x.nonneg i) (y.nonneg i)
  have hb : (∑ i, x i * y i) ≤ ∑ i, x i :=
    Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (x.nonneg i) (y.le_one i)
  rw [pairing, abs_of_nonneg (mul_nonneg zero_le_two hp)]
  exact mul_le_of_le_one_right zero_le_two (hb.trans_eq x.sum_eq_one)

theorem potential_opposite : limitPotential opposite = limitWeight := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  have hs : σ • site (mid 0) = opposite := by
    apply SimplexBoundary.ext
    intro i
    rw [SimplexBoundary.smul_apply, coe_site, mid_coord]
    fin_cases i <;> rfl
  rw [← hs, limit_smul, coe_site, limit_mid]

theorem dual_vertex (i : Fin 4) : dual (SimplexBoundary.vertex i) = 0 := by
  have hz : dual (SimplexBoundary.vertex (3 : Fin 4)) = 0 := by
    rw [← (contact_iff _ _).mp (center_contact 0), objective, coe_site, center_coord, limit_center]
    norm_num [faceCenter, pairing, Fin.sum_univ_succ, Pi.single_apply]
  have hs := dual_smul (Equiv.swap 3 i) (SimplexBoundary.vertex 3)
  rw [SimplexBoundary.smul_vertex, Equiv.swap_apply_left] at hs
  exact hs.trans hz

theorem boundary_nonneg (x : Boundary) : 0 ≤ limitPotential x := by
  obtain ⟨i,hi⟩ := x.exists_eq_zero
  have hx := dual_le x (SimplexBoundary.vertex i)
  simpa [dual_vertex, objective, pairing, Pi.single_apply, hi] using hx

/-- Reciprocity at a single contact gives a common upper support for
the dual and the negative of the primal potential. -/
theorem supports {x y : Boundary} (hxy : (x,y) ∈ contact) (hyx : (y,x) ∈ contact)
    (z : Boundary) :
    dual z ≤ dual y + (pairing x z - pairing x y) ∧
    -limitPotential z ≤ -limitPotential y + (pairing x z - pairing x y) := by
  constructor
  · have he := (contact_iff x y).mp hxy
    have hz := dual_le x z
    unfold objective at he hz
    linarith only [he,hz]
  · have he : objective y x ≤ objective z x := hyx z
    rw [objective, objective, pairing_comm y x, pairing_comm z x] at he
    linarith only [he]

variable (h : ∀ y : Boundary, ∃ x : Boundary, (x,y) ∈ contact ∧ (y,x) ∈ contact)
include h

theorem sum_constant (y z : Boundary) :
    dual y + limitPotential y = dual z + limitPotential z := by
  have hs : ∀ a : Boundary, ∃ x : Ambient,
      (∀ b, dual b ≤ dual a + (pairing x b - pairing x a) + 0) ∧
      (∀ b : Boundary, -limitPotential b ≤ -limitPotential a + (pairing x b - pairing x a) + 0) ∧
      ∀ b, |pairing x b| ≤ 2 := by
    intro a
    obtain ⟨x,hx,ha⟩ := h a
    exact ⟨x, fun b => by simpa only [add_zero] using (supports hx ha b).1,
      fun b => by simpa only [add_zero] using (supports hx ha b).2, pairing_abs x⟩
  by_contra hne
  let d := |(dual y + limitPotential y) - (dual z + limitPotential z)|
  have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨N,hN⟩ := exists_nat_gt (16/d)
  have hp : (0:ℝ) < N := lt_trans (by positivity : 0 < 16/d) hN
  have hb := common_support_oscillation (u := dual) (w := fun a => -limitPotential a)
    (ε := 0) hs (Nat.cast_pos.mp hp) y z
  have hl : 16 / (N:ℝ) < d := (div_lt_iff₀ hp).mpr (by
    rw [mul_comm]
    exact (div_lt_iff₀ hd).mp hN)
  exact hl.not_ge (by simpa only [d, sub_neg_eq_add, mul_zero, add_zero] using hb)

/-- The normalization is determined by evaluating the constant sum at
the midpoint opposite the distinguished edge. -/
theorem self_dual (y : Boundary) : dual y + limitPotential y = 2 * limitWeight := by
  rw [sum_constant h y opposite, dual_opposite, potential_opposite, two_mul]

theorem gap_comm (x y : Boundary) :
    objective x y - dual y = objective y x - dual x := by
  rw [objective, objective, pairing_comm x y]
  linarith only [self_dual h x, self_dual h y]

theorem sum_bound (x y : Boundary) :
    2 * limitWeight ≤ pairing x y + limitPotential x + limitPotential y := by
  rw [← self_dual h y]
  exact add_le_add_left (dual_le x y) _

theorem contact_identity (x y : Boundary) : (x,y) ∈ contact ↔
    pairing x y + limitPotential x + limitPotential y = 2 * limitWeight := by
  rw [contact_iff, objective, ← self_dual h y, add_left_inj]

theorem contact_symm {x y : Boundary} (hxy : (x,y) ∈ contact) : (y,x) ∈ contact := by
  rw [contact_identity h, pairing_comm y x, add_right_comm]
  exact (contact_identity h x y).mp hxy

theorem vertex_value (i : Fin 4) : limitPotential (SimplexBoundary.vertex i) = 2 * limitWeight := by
  simpa only [dual_vertex, zero_add] using self_dual h (SimplexBoundary.vertex i)

theorem potential_bounds (x : Boundary) :
    0 ≤ limitPotential x ∧ limitPotential x ≤ 2 * limitWeight := by
  refine ⟨boundary_nonneg x, ?_⟩
  rw [← self_dual h x]
  exact le_add_of_nonneg_left (dual_nonneg x)

end K3.Reciprocal
