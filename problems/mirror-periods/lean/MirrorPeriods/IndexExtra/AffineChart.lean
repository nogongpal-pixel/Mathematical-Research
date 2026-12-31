module

public import MirrorPeriods.IndexExtra.OpenAlgebra
public import MirrorPeriods.IndexExtra.Trivialization

/-!
# Weight-one coordinates and separation of finite orbits
-/

@[expose] public section
namespace MirrorPeriods.Index

variable {n : ℕ} {i j : Coord n} {x y : Cone n}

def coordChart (j : Coord n) : Set (Cone n) := {x | x.coord j ≠ 0}

noncomputable def normalized (j : Coord n) (x : Cone n) : Ambient n :=
  fun i => x.coord i / x.coord j ^ (weight i).toNat

theorem coordChart_open (j : Coord n) : ConeOpen (coordChart j) := by
  have h : coordChart j = principal (MvPolynomial.X j) := by
    ext x; simp [coordChart,mem_principal]
  rw [h]; exact coneOpen_principal _

theorem coordChart_iff (t : Transport x y) : y ∈ coordChart j ↔ x ∈ coordChart j := by
  change y.coord j ≠ 0 ↔ x.coord j ≠ 0
  rw [t.maps,translate,mul_ne_zero_iff,and_iff_right (Units.ne_zero _)]

theorem normalized_regular (j i : Coord n) :
    RegOn (coordChart j) (fun x => normalized j x i) :=
  (reg_coord _ i).div ((reg_coord _ j).pow _) fun _ hx => pow_ne_zero _ hx

theorem normalized_scale (hj : weight j = 1) (u : ℂˣ) (x : Cone n) :
    normalized j (u • x) = normalized j x := by
  funext i
  rw [normalized,normalized,← weightedOrbit_unit]
  simp only [weightedOrbit,hj,Int.toNat_one,pow_one,mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero _ u.ne_zero)

theorem normalized_eq (hx : x ∈ coordChart j) :
    normalized j x = ((Units.mk0 (x.coord j) hx)⁻¹ • x).coord := by
  rw [← weightedOrbit_unit]
  funext i
  simp [weightedOrbit,normalized,div_eq_mul_inv,mul_comm]
  exact Or.inl rfl

theorem normalized_same (hx : x ∈ coordChart j) (hy : y ∈ coordChart j)
    (h : normalized j x = normalized j y) : point x = point y := by
  rw [normalized_eq hx,normalized_eq hy] at h
  have hp := congrArg point (Cone.ext h)
  have hs (a : Cone n) (z : ℂˣ) : point (z • a) = point a :=
    (point_eq _ _).mpr ⟨z,rfl⟩
  simpa only [hs] using hp

noncomputable def affinePoint (hj : weight j = 1) : Hypersurface n → Ambient n :=
  Quotient.lift (s := MulAction.orbitRel ℂˣ (Cone n)) (normalized j) (by
    intro x y h
    obtain ⟨u,rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
    exact normalized_scale hj u y
  )

theorem affinePoint_point (hj : weight j = 1) (x : Cone n) :
    affinePoint hj (point x) = normalized j x := rfl

theorem restricted_lift (r : restricted n) :
    ∃ g : Diagonal n, project n g ∈ restricted n ∧
      ∀ x : Cone n, r • point x = point (g • x) := by
  obtain ⟨g,hg⟩ := (show Function.Surjective (project n) from QuotientGroup.mk'_surjective _) r.val
  refine ⟨g,hg.symm ▸ r.property,?_⟩
  intro x
  change r.val • point x = _
  rw [← hg,point_project]

theorem affinePoint_free (hn : 2 ≤ n) (hj : weight j = 1) (hx : x ∈ coordChart j)
    (h : OffPairs x.coord) {r : restricted n}
    (he : affinePoint hj (r • point x) = affinePoint hj (point x)) : r = 1 := by
  obtain ⟨g,hg,hr⟩ := restricted_lift r
  apply free_points hn x h r
  rw [hr] at he ⊢
  exact normalized_same ((coordChart_iff (Transport.diagonal x g hg)).mpr hx) hx he

theorem affinePoint_regular (hj : weight j = 1) (r : restricted n) (i : Coord n) :
    RegOn (coordChart j) (fun x => affinePoint hj (r • point x) i) := by
  obtain ⟨g,hg,hr⟩ := restricted_lift r
  simp only [hr,affinePoint_point]
  apply (normalized_regular j i).translate (F := fun x => g • x)
    (f := representation n g) (fun _ => rfl)
  exact fun x hx => (coordChart_iff (Transport.diagonal x g hg)).mpr hx

theorem restricted_finite (hn : 2 ≤ n) : Finite (restricted n) := by
  apply Nat.finite_of_card_ne_zero
  intro h
  have he := restricted_size hn
  rw [h,Nat.cast_zero] at he
  exact (defect_bound n hn).1.ne he

open MvPolynomial Finset

/-- A polynomial nonzero at one prescribed point, vanishing at a finite
family of other points. -/
theorem separate_finite {ι : Type} [Fintype ι] (u : ι → Ambient n) (s : ι)
    (hs : ∀ r, r ≠ s → u r ≠ u s) :
    ∃ p : ConePoly n, eval (u s) p ≠ 0 ∧ ∀ r, r ≠ s → eval (u r) p = 0 := by
  classical
  have h (r : ι) : ∃ i : Coord n, r ≠ s → u s i ≠ u r i := by
    by_cases hr : r = s
    · exact ⟨.inr (firstSlot n),fun hh => (hh hr).elim⟩
    by_contra! h
    exact hs r hr (funext fun i => (h i).2.symm)
  obtain ⟨j,hj⟩ := Classical.axiomOfChoice h
  let p : ConePoly n := ∏ r ∈ univ.erase s, (X (j r) - C (u r (j r)))
  refine ⟨p,?_,?_⟩
  · simp only [p,map_prod,prod_ne_zero_iff,map_sub,eval_X,eval_C]
    exact fun r hr => sub_ne_zero.mpr (hj r (mem_erase.mp hr).1)
  intro r hr
  simp only [p,map_prod,map_sub,eval_X,eval_C]
  exact prod_eq_zero (mem_erase.mpr ⟨hr,mem_univ r⟩) (sub_self _)

end MirrorPeriods.Index
