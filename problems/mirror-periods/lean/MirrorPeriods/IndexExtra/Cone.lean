module

public import MirrorPeriods.IndexExtra.Free

/-!
# Weighted projective points of the hypersurface
-/

@[expose] public section
namespace MirrorPeriods.Index

/-- A nonzero point on the affine hypersurface. -/
@[ext] structure Cone (n : ℕ) where
  coord : Ambient n
  equation : potential coord = 0
  nonzero : coord ≠ 0

variable {n : ℕ}

noncomputable def scaleCone (z : ℂˣ) (x : Cone n) : Cone n where
  coord := translate (scaleFactor z) x.coord
  equation := by
    rw [(scale_homogeneous n z).potential,x.equation,mul_zero]
  nonzero := translate_ne _ x.nonzero

noncomputable def linearCone (g : Diagonal n) (x : Cone n) : Cone n where
  coord := translate (actionFactor g.val) x.coord
  equation := by rw [potential_fixed,x.equation]
  nonzero := translate_ne _ x.nonzero

theorem translate_one (x : Ambient n) : translate 1 x = x := by
  funext i; simp [translate]

theorem translate_mul (a b : Coord n → ℂˣ) (x : Ambient n) :
    translate (a*b) x = translate a (translate b x) := by
  funext i; simp [translate,mul_assoc]

noncomputable instance scaleAction : MulAction ℂˣ (Cone n) where
  smul := scaleCone
  one_smul x := by
    change scaleCone 1 x = x
    apply Cone.ext
    funext i; simp [scaleCone,translate,scaleFactor]
  mul_smul a b x := by
    change scaleCone (a*b) x = scaleCone a (scaleCone b x)
    apply Cone.ext
    funext i; simp [scaleCone,translate,scaleFactor,mul_zpow,mul_assoc]

noncomputable instance linearAction : MulAction (Diagonal n) (Cone n) where
  smul := linearCone
  one_smul x := by
    change linearCone 1 x = x
    apply Cone.ext
    change translate (representation n 1) x.coord = _
    rw [map_one,translate_one]
  mul_smul g h x := by
    change linearCone (g*h) x = linearCone g (linearCone h x)
    apply Cone.ext
    change translate (representation n (g*h)) x.coord = _
    rw [map_mul,translate_mul]; rfl

theorem cone_commute (z : ℂˣ) (g : Diagonal n) (x : Cone n) :
    z • g • x = g • z • x := by
  apply Cone.ext
  change translate (scaleFactor z) (translate (representation n g) x.coord) =
    translate (representation n g) (translate (scaleFactor z) x.coord)
  rw [← translate_mul,← translate_mul,mul_comm]

/-- Complex points of the weighted projective hypersurface. -/
def Hypersurface (n : ℕ) := MulAction.orbitRel.Quotient ℂˣ (Cone n)

noncomputable def point (x : Cone n) : Hypersurface n := Quotient.mk (MulAction.orbitRel ℂˣ (Cone n)) x

theorem point_eq (x y : Cone n) : point x = point y ↔ ∃ z : ℂˣ, z • y = x := by
  exact Quotient.eq.trans (MulAction.orbitRel_apply.trans MulAction.mem_orbit_iff)

noncomputable def pointEnd (g : Diagonal n) : Function.End (Hypersurface n) :=
  Quotient.map (sa := MulAction.orbitRel ℂˣ (Cone n)) (sb := MulAction.orbitRel ℂˣ (Cone n))
    (fun x => g • x) (by
      intro x y h
      obtain ⟨z,rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
      exact MulAction.orbitRel_apply.mpr ⟨z,cone_commute z g y⟩
    )

theorem pointEnd_apply (g : Diagonal n) (x : Cone n) :
    pointEnd g (point x) = point (g • x) := rfl

theorem point_surjective (n : ℕ) : Function.Surjective (point (n := n)) := by
  exact Quotient.mk_surjective

noncomputable def pointAction (n : ℕ) : Diagonal n →* Function.End (Hypersurface n) where
  toFun := pointEnd
  map_one' := by
    funext x
    obtain ⟨y,rfl⟩ := point_surjective n x
    change point (1 • y) = point y
    rw [one_smul]
  map_mul' := by
    intro g h
    funext x
    obtain ⟨y,rfl⟩ := point_surjective n x
    change point ((g*h) • y) = point (g • h • y)
    rw [mul_smul]

theorem point_grade_kernel (n : ℕ) :
    Subgroup.zpowers (gradeGen n) ≤ (pointAction n).ker := by
  intro g hg
  obtain ⟨z,hz⟩ := (project_scaling g).mp ((QuotientGroup.eq_one_iff _).mpr hg)
  apply MonoidHom.mem_ker.mpr
  funext x
  obtain ⟨y,rfl⟩ := point_surjective n x
  change point (g • y) = point y
  apply (point_eq _ _).mpr
  refine ⟨z,Cone.ext ?_⟩
  change translate (scaleFactor z) y.coord = translate (representation n g) y.coord
  rw [hz]

noncomputable def toricAction (n : ℕ) : Toric n →* Function.End (Hypersurface n) :=
  QuotientGroup.lift _ (pointAction n) (point_grade_kernel n)

noncomputable instance toricMulAction : MulAction (Toric n) (Hypersurface n) :=
  MulAction.ofEndHom (toricAction n)

theorem point_project (g : Diagonal n) (x : Cone n) :
    project n g • point x = point (g • x) := rfl

/-- Complex points of the requested cyclic quotient. -/
def QuotientPoints (n : ℕ) := MulAction.orbitRel.Quotient (restricted n) (Hypersurface n)

theorem free_points (hn : 2 ≤ n) (x : Cone n) (hx : OffPairs x.coord)
    (a : restricted n) (ha : a • point x = point x) : a = 1 := by
  apply Subtype.ext
  change a.val = 1
  change a.val • point x = point x at ha
  have hs : Function.Surjective (project n) := QuotientGroup.mk'_surjective _
  obtain ⟨g,hg⟩ := hs a.val
  rw [← hg,point_project] at ha
  obtain ⟨z,hz⟩ := (point_eq _ _).mp ha
  rw [← hg]
  exact free_off_pairs hn (hg.symm ▸ a.property) hx (congrArg Cone.coord hz.symm)

end MirrorPeriods.Index
