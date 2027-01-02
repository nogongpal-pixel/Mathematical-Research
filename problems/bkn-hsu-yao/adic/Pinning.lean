/- Model ID: GPT-6 (exact ID unavailable) -/
import RootData

/-! The character normalization in the two rank-one factors. -/

noncomputable section
namespace BKN.Five.Split
open Matrix Binary
set_option maxHeartbeats 800000

section Special
variable {R : Type*} [CommRing R]

def scale : Rˣ →* Highest.Special R where
  toFun := Highest.scaling
  map_one' := Subtype.ext (by simp [Highest.scaling, Matrix.ext_iff.symm, Matrix.one_apply])
  map_mul' x y := Subtype.ext (by simp [Highest.scaling, mul_comm])


def torus : T R →* Highest.ProductGroup R :=
  (MonoidHom.id Rˣ).prodMap (scale.prodMap scale)

theorem torus_injective : Function.Injective (torus (R:=R)) :=
  fun _ _ h => Prod.ext (congrArg (fun g : Highest.ProductGroup R => g.1) h)
    (Prod.ext (Units.ext (congrArg (fun g : Highest.ProductGroup R => g.2.1 0 0) h))
      (Units.ext (congrArg (fun g : Highest.ProductGroup R => g.2.2 0 0) h)))

theorem scale_step (x : Rˣ) (u : R) :
    scale x * Highest.step u = Highest.step (((x^2 : Rˣ):R) * u) * scale x := by
  apply Subtype.ext
  simp [scale, Highest.scaling, Highest.step, sq, mul_assoc, mul_comm]

def rootGroup (b : Bool) (u : R) : Highest.ProductGroup R :=
  if b then (1,1,Highest.step u) else (1,Highest.step u,1)

theorem sl_root (b : Bool) (q : T R) (u : R) :
    torus q * rootGroup b u =
      rootGroup b ((character (groupDatum.root (b,false)) q : R) * u) * torus q := by
  change _ = rootGroup b ((character (axis 2 (b,false)) q : R) * u) * torus q
  cases b <;> simp [rootGroup, torus, character, axis, Prod.ext_iff, scale_step, zpow_ofNat]

def rankOne (b : Bool) (a : Highest.Special R) : Highest.ProductGroup R :=
  if b then (1,1,a) else (1,a,1)

theorem sl_coroot (b : Bool) (x : Rˣ) :
    torus (cochar (groupDatum.coroot (b,false)) x) = rankOne b (scale x) := by
  change torus (cochar (axis 1 (b,false)) x) = _
  cases b <;> simp [axis, cochar, torus, rankOne]

end Special

def project : Highest.Special ℂ →* PGLTwo :=
  (QuotientGroup.mk' (Subgroup.center GLTwo)).comp SpecialLinearGroup.toGL

def adjointOne (b : Bool) (a : Highest.Special ℂ) : Dual :=
  if b then (1,1,project a) else (1,project a,1)

private theorem proj_scalar (x : ℂˣ) :
    QuotientGroup.mk' (Subgroup.center GLTwo)
      (Units.map (algebraMap ℂ Square).toMonoidHom x) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr (by
    rw [GeneralLinearGroup.center_eq_range_units]
    exact ⟨x,rfl⟩)

private theorem lift_square (x : ℂˣ) :
    diagonalRep (x^2) = Units.map (algebraMap ℂ Square).toMonoidHom x *
      SpecialLinearGroup.toGL (scale x) := by
  apply Units.ext
  change grid (↑(x^2) : ℂ) = Matrix.scalar _ (x:ℂ) * (Highest.scaling x).val
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [grid, Matrix.scalar_apply, Highest.scaling, sq]

theorem proj_scale (x : ℂˣ) : adjointTorus (x^2) = project (scale x) := by
  rw [adjointTorus, MonoidHom.comp_apply, lift_square, map_mul, proj_scalar, one_mul]
  rfl

theorem adjoint_injective : Function.Injective adjointTorus := by
  rw [injective_iff_map_eq_one]
  intro x h
  have hx : diagonalRep x ∈ Subgroup.center GLTwo := (QuotientGroup.eq_one_iff _).mp h
  rw [GeneralLinearGroup.center_eq_range_units] at hx
  obtain ⟨y,hy⟩ := hx
  have he : Matrix.scalar (Fin 2) (y:ℂ) = grid (x:ℂ) := congrArg Units.val hy
  have ha := congrArg (fun A : Square => A 0 0) he
  have hb := congrArg (fun A : Square => A 1 1) he
  simp [Matrix.scalar_apply, grid] at ha hb
  exact Units.ext (ha.symm.trans (congrArg Units.val hb))

theorem dual_injective : Function.Injective dualTorus :=
  fun _ _ h => Prod.ext (congrArg (fun g : Dual => g.1) h)
    (Prod.ext (adjoint_injective (congrArg (fun g : Dual => g.2.1) h))
      (adjoint_injective (congrArg (fun g : Dual => g.2.2) h)))

private theorem diag_step (x : ℂˣ) (u : ℂ) :
    diagonalRep x * SpecialLinearGroup.toGL (Highest.step u) =
      SpecialLinearGroup.toGL (Highest.step ((x:ℂ)*u)) * diagonalRep x := by
  apply Units.ext
  change grid x * (Highest.step u).val = (Highest.step ((x:ℂ)*u)).val * grid x
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [grid, Highest.step]

private theorem proj_step (x : ℂˣ) (u : ℂ) :
    adjointTorus x * project (Highest.step u) =
      project (Highest.step ((x:ℂ)*u)) * adjointTorus x := by
  have h := congrArg (QuotientGroup.mk' (Subgroup.center GLTwo)) (diag_step x u)
  simpa only [map_mul, adjointTorus, project, MonoidHom.comp_apply] using h

theorem pgl_root (b : Bool) (q : T ℂ) (u : ℂ) :
    dualTorus q * adjointOne b (Highest.step u) =
      adjointOne b (Highest.step ((character (dualDatum.root (b,false)) q : ℂ) * u)) *
      dualTorus q := by
  change _ = adjointOne b (Highest.step ((character (axis 1 (b,false)) q : ℂ) * u)) * _
  cases b <;> simp [adjointOne, dualTorus, character, axis, Prod.ext_iff, proj_step]

theorem pgl_coroot (b : Bool) (x : ℂˣ) :
    dualTorus (cochar (dualDatum.coroot (b,false)) x) = adjointOne b (scale x) := by
  change dualTorus (cochar (axis 2 (b,false)) x) = _
  cases b <;> simp [axis, cochar, dualTorus, adjointOne, zpow_ofNat, proj_scale]

/-- The degree character on the group of points is the first coordinate. -/
def nu {R : Type*} [CommRing R] : Highest.ProductGroup R →* Rˣ := MonoidHom.fst _ _

theorem nu_torus {R : Type*} [CommRing R] (q : T R) : nu (torus q) = character eZ q := by
  simp [nu, torus, eZ, character]

theorem nu_dual (x : ℂˣ) : dualTorus (cochar eZ x) = (x,1,1) := by
  simp [dualTorus, eZ, cochar]

theorem grading (x : ℂˣ) :
    dualTorus (cochar eZ x) ∈ Subgroup.center Dual ∧
    ∀ p : Binary.Space, representation (dualTorus (cochar eZ x)) p = (x:ℂ) • p := by
  rw [nu_dual]
  refine ⟨Subgroup.mem_center_iff.mpr fun g => ?_, degree_one x⟩
  simp [Prod.ext_iff, mul_comm]

def lgroup (W : Type*) [Group W] : Dual × W →* Module.End ℂ Binary.Space :=
  representation.comp (MonoidHom.fst _ _)

theorem trivial_weil (W : Type*) [Group W] :
    (∀ w : W, lgroup W (1,w) = 1) ∧ ∀ g, lgroup W (g,1) = representation g :=
  ⟨fun _ => map_one representation, fun _ => rfl⟩

end BKN.Five.Split
#print axioms BKN.Five.Split.torus_injective
#print axioms BKN.Five.Split.sl_root
#print axioms BKN.Five.Split.sl_coroot
#print axioms BKN.Five.Split.dual_injective
#print axioms BKN.Five.Split.pgl_root
#print axioms BKN.Five.Split.pgl_coroot
#print axioms BKN.Five.Split.nu_torus
#print axioms BKN.Five.Split.grading
#print axioms BKN.Five.Split.trivial_weil
