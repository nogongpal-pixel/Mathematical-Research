module

public import MirrorPeriods.IndexExtra.SmoothSections

/-!
# The effective action on the open cone and uniqueness of transports
-/

@[expose] public section
namespace MirrorPeriods.Index

variable {n : ℕ}

noncomputable def scaling (n : ℕ) : ℂˣ →* (Coord n → ℂˣ) where
  toFun := scaleFactor
  map_one' := by
    funext i
    simp [scaleFactor]
  map_mul' := by
    intro z w
    funext i
    simp [scaleFactor,mul_zpow]

/-- The effective diagonal factors for the quotient of the affine cone. -/
noncomputable def orbitFactors (n : ℕ) : Subgroup (Coord n → ℂˣ) :=
  (scaling n).range ⊔ ((restricted n).comap (project n)).map (representation n)

theorem orbitFactors_iff {f : Coord n → ℂˣ} : f ∈ orbitFactors n ↔
    ∃ z : ℂˣ, ∃ g : Diagonal n, project n g ∈ restricted n ∧
      scaling n z * representation n g = f := by
  rw [orbitFactors,Subgroup.mem_sup]
  constructor
  · rintro ⟨_,⟨z,rfl⟩,_,⟨g,hg,rfl⟩,rfl⟩
    exact ⟨z,g,hg,rfl⟩
  rintro ⟨z,g,hg,rfl⟩
  exact ⟨_,⟨z,rfl⟩,_,⟨g,hg,rfl⟩,rfl⟩

theorem orbit_homogeneous {f : Coord n → ℂˣ} (hf : f ∈ orbitFactors n) :
    ∃ c : ℂˣ, Homogeneous f c := by
  obtain ⟨z,g,_,rfl⟩ := orbitFactors_iff.mp hf
  refine ⟨z^loopDegree n,(homogeneous_iff _ _).mpr ?_⟩
  intro x
  rw [translate_mul]
  change potential (translate (scaleFactor z) (translate (actionFactor g.val) x)) = _
  rw [(scale_homogeneous n z).potential,potential_fixed]

theorem orbit_free (hn : 2 ≤ n) {v : Ambient n} (hv : OffPairs v)
    {f : Coord n → ℂˣ} (hf : f ∈ orbitFactors n) (he : translate f v = v) :
    f = 1 := by
  obtain ⟨z,g,hg,rfl⟩ := orbitFactors_iff.mp hf
  have hi := congrArg (translate (scaling n z⁻¹)) he
  rw [← translate_mul,map_inv,inv_mul_cancel_left] at hi
  rw [← map_inv] at hi
  have hp := free_off_pairs (z := z⁻¹) hn hg hv hi
  obtain ⟨w,hw⟩ := (project_scaling g).mp hp
  change representation n g = scaling n w at hw
  rw [hw,← map_mul] at he ⊢
  rw [weighted_free_off_pairs (z := z*w) hv he,map_one]

/-- A change of lift of a point in the weighted and finite quotient. -/
structure Transport (x y : Cone n) where
  factor : Coord n → ℂˣ
  mem : factor ∈ orbitFactors n
  maps : y.coord = translate factor x.coord

variable {x y z : Cone n}

noncomputable def Transport.identity (x : Cone n) : Transport x x :=
  ⟨1,(orbitFactors n).one_mem,(translate_one _).symm⟩

noncomputable def Transport.inverse (t : Transport x y) : Transport y x where
  factor := t.factor⁻¹
  mem := (orbitFactors n).inv_mem t.mem
  maps := by
    rw [t.maps,← translate_mul,inv_mul_cancel,translate_one]

noncomputable def Transport.comp (s : Transport y z) (t : Transport x y) : Transport x z where
  factor := s.factor * t.factor
  mem := (orbitFactors n).mul_mem s.mem t.mem
  maps := by
    rw [translate_mul,← t.maps,← s.maps]

theorem Transport.same (hn : 2 ≤ n) (hx : OffPairs x.coord)
    (s t : Transport x y) : s = t := by
  have h := orbit_free hn hx (s.inverse.comp t).mem (s.inverse.comp t).maps.symm
  change s.factor⁻¹ * t.factor = 1 at h
  have he := inv_mul_eq_one.mp h
  cases s
  cases t
  simp only at he
  congr

noncomputable def Transport.scale (x : Cone n) (u : ℂˣ) : Transport x (u • x) :=
  ⟨scaling n u,show scaling n u ∈ orbitFactors n from
    (show (scaling n).range ≤ orbitFactors n from le_sup_left) ⟨u,rfl⟩,rfl⟩

noncomputable def Transport.diagonal (x : Cone n) (g : Diagonal n)
    (hg : project n g ∈ restricted n) : Transport x (g • x) where
  factor := representation n g
  mem := orbitFactors_iff.mpr ⟨1,g,hg,by rw [map_one,one_mul]⟩
  maps := rfl

theorem Transport.decompose (t : Transport x y) :
    ∃ u : ℂˣ, ∃ g : Diagonal n, project n g ∈ restricted n ∧ y = u • g • x := by
  obtain ⟨u,g,hg,hf⟩ := orbitFactors_iff.mp t.mem
  refine ⟨u,g,hg,Cone.ext ?_⟩
  rw [t.maps,← hf,translate_mul]; rfl

theorem Transport.off (t : Transport x y) (hx : OffPairs x.coord) : OffPairs y.coord := by
  rw [t.maps]
  exact hx.translate _

noncomputable def quotientPoint (x : Cone n) : QuotientPoints n :=
  Quotient.mk (MulAction.orbitRel (restricted n) (Hypersurface n)) (point x)

theorem quotientPoint_eq (x y : Cone n) :
    quotientPoint y = quotientPoint x ↔ Nonempty (Transport x y) := by
  have h : quotientPoint y = quotientPoint x ↔ ∃ g : restricted n, g • point x = point y :=
    Quotient.eq.trans (MulAction.orbitRel_apply.trans MulAction.mem_orbit_iff)
  rw [h]
  constructor
  · rintro ⟨g,hg⟩
    have hs : Function.Surjective (project n) := QuotientGroup.mk'_surjective _
    obtain ⟨a,ha⟩ := hs g.val
    change g.val • point x = point y at hg
    rw [← ha,point_project] at hg
    obtain ⟨u,hu⟩ := (point_eq _ _).mp hg.symm
    have hm : project n a ∈ restricted n := ha.symm ▸ g.property
    subst y
    exact ⟨(Transport.scale _ u).comp (Transport.diagonal x a hm)⟩
  rintro ⟨t⟩
  obtain ⟨u,g,hg,rfl⟩ := t.decompose
  refine ⟨⟨_,hg⟩,?_⟩
  change project n g • point x = _
  rw [point_project]
  exact (point_eq _ _).mpr ⟨u,rfl⟩ |>.symm

end MirrorPeriods.Index
