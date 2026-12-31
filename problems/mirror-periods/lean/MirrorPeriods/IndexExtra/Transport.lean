module

public import MirrorPeriods.IndexExtra.OrbitFactors

/-!
# Linear transport of tangent vectors along quotient orbits
-/

@[expose] public section
namespace MirrorPeriods.Index

variable {n k : ℕ} {x y z : Cone n}

noncomputable def Transport.push (t : Transport x y) :
    ProjectiveTangent x →ₗ[ℂ] ProjectiveTangent y :=
  projectivePush (Classical.choose_spec (orbit_homogeneous t.mem)) t.maps

theorem Transport.push_mk (t : Transport x y) (v : tangentAt x) :
    t.push ((vertical x).mkQ v) = (vertical y).mkQ
      (tangentPush (Classical.choose_spec (orbit_homogeneous t.mem)) t.maps v) := rfl

theorem Transport.push_comp (s : Transport y z) (t : Transport x y) (v : ProjectiveTangent x) :
    (s.comp t).push v = s.push (t.push v) := by
  obtain ⟨w,rfl⟩ := (vertical x).mkQ_surjective v
  rw [push_mk,push_mk,push_mk]
  apply congrArg (vertical z).mkQ
  exact Subtype.ext (translate_mul s.factor t.factor w.val)

theorem Transport.push_identity (v : ProjectiveTangent x) :
    (Transport.identity x).push v = v := by
  obtain ⟨w,rfl⟩ := (vertical x).mkQ_surjective v
  rw [push_mk]
  exact congrArg (vertical x).mkQ (Subtype.ext (translate_one w.val))

theorem Transport.push_inverse (t : Transport x y) (v : ProjectiveTangent x) :
    t.inverse.push (t.push v) = v := by
  rw [← push_comp]
  have ht : t.inverse.comp t = identity x := by
    simp [inverse,comp,identity]
  rw [ht,push_identity]

theorem Transport.inverse_push (t : Transport x y) (v : ProjectiveTangent y) :
    t.push (t.inverse.push v) = v := by
  rw [← push_comp]
  have ht : t.comp t.inverse = identity y := by
    simp [inverse,comp,identity]
  rw [ht,push_identity]

noncomputable def Transport.equiv (t : Transport x y) :
    ProjectiveTangent x ≃ₗ[ℂ] ProjectiveTangent y :=
  LinearEquiv.ofLinearMap t.push t.inverse.push
    (LinearMap.ext t.inverse_push) (LinearMap.ext t.push_inverse)

noncomputable def Transport.blocks (t : Transport x y) (v : Blocks x k) : Blocks y k :=
  fun j i => t.push (v j i)

theorem Transport.blocks_comp (s : Transport y z) (t : Transport x y) (v : Blocks x k) :
    (s.comp t).blocks v = s.blocks (t.blocks v) :=
  funext fun _ => funext fun _ => push_comp _ _ _

theorem Transport.blocks_identity (v : Blocks x k) : (Transport.identity x).blocks v = v :=
  funext fun _ => funext fun _ => push_identity _

theorem Transport.blocks_scale (u : ℂˣ) (v : Blocks x k) :
    (Transport.scale x u).blocks v = scaleBlocks u v := rfl

theorem Transport.blocks_diagonal (g : Diagonal n) (hg : project n g ∈ restricted n)
    (v : Blocks x k) : (Transport.diagonal x g hg).blocks v = diagonalBlocks g v := rfl

theorem Transport.blocks_inverse (t : Transport x y) (v : Blocks x k) :
    t.inverse.blocks (t.blocks v) = v :=
  funext fun _ => funext fun _ => t.push_inverse _

theorem Transport.blocks_surjective (t : Transport x y) :
    Function.Surjective (t.blocks (k := k)) :=
  fun v => ⟨t.inverse.blocks v,funext fun _ => funext fun _ => t.inverse_push _⟩

def OrbitInvariant (T : TensorValues n k) : Prop :=
  ∀ (x y : Cone n) (t : Transport x y) (hx : OffPairs x.coord) (v : Blocks x k),
    T y (t.off hx) (t.blocks v) = T x hx v

theorem orbitInvariant_iff (hn : 2 ≤ n) (T : TensorValues n k) :
    OrbitInvariant T ↔ GradingInvariant T ∧ DiagonalInvariant T := by
  constructor
  · intro h
    exact ⟨fun x hx z => h x _ (Transport.scale x z) hx,
      fun x hx g hg => h x _ (Transport.diagonal x g hg) hx⟩
  rintro ⟨hs,hd⟩ x y t hx v
  obtain ⟨u,g,hg,rfl⟩ := t.decompose
  have ht := Transport.same hn hx t ((Transport.scale _ u).comp (Transport.diagonal x g hg))
  subst t
  rw [Transport.blocks_comp,Transport.blocks_scale,Transport.blocks_diagonal,
    hs _ (hx.linear g),hd _ hx _ hg]

end MirrorPeriods.Index
