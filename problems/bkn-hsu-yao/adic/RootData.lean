/- Model ID: GPT-6 (exact ID unavailable) -/
import JetDet
import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.LinearAlgebra.RootSystem.Reduced

/-! Integral based root data for the two split groups in the twist example. -/

noncomputable section
namespace BKN.Five.Split

set_option maxHeartbeats 800000

abbrev Idx := Bool × Bool

def eZ : Expo := (1,0,0)
def eA : Expo := (0,1,0)
def eB : Expo := (0,0,1)

def first : Expo →ₗ[ℤ] ℤ := LinearMap.fst ℤ _ _
def second : Expo →ₗ[ℤ] ℤ := (LinearMap.fst ℤ _ _).comp (LinearMap.snd ℤ _ _)
def third : Expo →ₗ[ℤ] ℤ := (LinearMap.snd ℤ _ _).comp (LinearMap.snd ℤ _ _)

def dot : Expo →ₗ[ℤ] Expo →ₗ[ℤ] ℤ :=
  first.smulRight first + second.smulRight second + third.smulRight third

theorem eval_dot (x y : Expo) :
    dot x y = x.1 * y.1 + x.2.1 * y.2.1 + x.2.2 * y.2.2 := rfl

def dualCoords (f : Expo →ₗ[ℤ] ℤ) : Expo := (f eZ, f eA, f eB)

private theorem expansion (x : Expo) : x.1 • eZ + x.2.1 • eA + x.2.2 • eB = x := by
  simp [eZ, eA, eB]

private theorem dot_inv : Function.LeftInverse dualCoords dot := by
  intro x
  simp [dualCoords, eval_dot, eZ, eA, eB]

private theorem inv_dot : Function.RightInverse dualCoords dot := by
  intro f
  refine LinearMap.ext fun x => ?_
  have h := congrArg f (expansion x)
  simp only [map_add, map_smul, smul_eq_mul] at h
  simpa only [eval_dot, dualCoords, mul_comm] using h

private theorem symmetric : dot.flip = dot := by
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  simp only [LinearMap.flip_apply, eval_dot, mul_comm]

private theorem bij : Function.Bijective dot :=
  Function.bijective_iff_has_inverse.mpr ⟨dualCoords, dot_inv, inv_dot⟩

instance perfect : dot.IsPerfPair := ⟨bij, symmetric.symm ▸ bij⟩

/-- The first bit chooses a factor. The second bit indicates the negative root. -/
def axis (n : ℤ) (i : Idx) : Expo :=
  let a := if i.2 then -n else n
  if i.1 then (0,0,a) else (0,a,0)

def roots : Idx ↪ Expo := ⟨axis 2, by decide⟩
def coroots : Idx ↪ Expo := ⟨axis 1, by decide⟩

def swapSigns (i : Idx) : Equiv.Perm Idx := Equiv.swap (i.1,false) (i.1,true)

def groupDatum : RootDatum Idx Expo Expo where
  toLinearMap := dot
  root := roots
  coroot := coroots
  root_coroot_two := by decide
  reflectionPerm := swapSigns
  reflectionPerm_root := by decide
  reflectionPerm_coroot := by decide

def dualDatum : RootDatum Idx Expo Expo := groupDatum.flip

def positive : Finset Idx := {(false,false), (true,false)}

private theorem axes_indep {n : ℤ} (hn : n ≠ 0) :
    LinearIndepOn ℤ (axis n) (positive : Set Idx) := by
  rw [positive, Finset.coe_insert, Finset.coe_singleton, LinearIndepOn.pair_iff _ (by decide)]
  simp [axis, Prod.ext_iff, hn]

private theorem sign_mem (n : ℤ) (i : Idx) :
    axis n i ∈ AddSubmonoid.closure (axis n '' (positive : Set Idx)) ∨
    -axis n i ∈ AddSubmonoid.closure (axis n '' (positive : Set Idx)) := by
  have h : axis n (i.1,false) ∈ AddSubmonoid.closure (axis n '' (positive : Set Idx)) :=
    AddSubmonoid.subset_closure ⟨(i.1,false), (show ∀ j : Bool, (j,false) ∈ positive by decide) i.1, rfl⟩
  rcases i with ⟨_|_, _|_⟩ <;> simp_all [axis]

def groupBase : groupDatum.Base where
  support := positive
  linearIndepOn_root := axes_indep (n:=2) (by decide)
  linearIndepOn_coroot := axes_indep (n:=1) (by decide)
  root_mem_or_neg_mem := sign_mem 2
  coroot_mem_or_neg_mem := sign_mem 1

def dualBase : dualDatum.Base := groupBase.flip

private theorem axis_reduced {n : ℤ} (hn : n ≠ 0) (i j : Idx) :
    ¬LinearIndependent ℤ ![axis n i, axis n j] →
      axis n i = axis n j ∨ axis n i = -axis n j := by
  rcases i with ⟨_|_, _|_⟩ <;> rcases j with ⟨_|_, _|_⟩
  all_goals simp [axis, Prod.ext_iff, LinearIndependent.pair_iff, hn, and_comm]

instance reduced : groupDatum.IsReduced := ⟨axis_reduced (n:=2) (by decide)⟩
instance reducedDual : dualDatum.IsReduced := ⟨axis_reduced (n:=1) (by decide)⟩

theorem based :
    groupDatum.IsReduced ∧ dualDatum.IsReduced ∧
    groupBase.flip = dualBase ∧
    dualDatum.root = groupDatum.coroot ∧ dualDatum.coroot = groupDatum.root ∧
    (∀ i, groupDatum.root i = axis 2 i) ∧
    (∀ i, dualDatum.root i = axis 1 i) :=
  ⟨reduced, reducedDual, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩

/-- Dominance with respect to the upper triangular Borel. -/
def Dominant (a : Expo) : Prop :=
  ∀ i ∈ groupBase.support, 0 ≤ groupDatum.toLinearMap a (groupDatum.coroot i)

theorem dominant (a : Expo) : Dominant a ↔ 0 ≤ a.2.1 ∧ 0 ≤ a.2.2 := by
  change (∀ i ∈ positive, 0 ≤ dot a (axis 1 i)) ↔ _
  simp [positive, axis, eval_dot]

section Coordinates
variable {R : Type*} [CommRing R]

abbrev T (R : Type*) [CommRing R] := Rˣ × Rˣ × Rˣ

def character (a : Expo) (q : T R) : Rˣ :=
  q.1 ^ a.1 * q.2.1 ^ a.2.1 * q.2.2 ^ a.2.2

def cochar (b : Expo) (x : Rˣ) : T R :=
  (x ^ b.1, x ^ b.2.1, x ^ b.2.2)

theorem pairing (a b : Expo) (x : Rˣ) :
    character a (cochar b x) = x ^ groupDatum.toLinearMap a b := by
  change _ = x ^ dot a b
  simp only [character, cochar, ← zpow_mul, ← zpow_add, eval_dot, mul_comm]

def charHom (a : Expo) : T R →* Rˣ where
  toFun := character a
  map_one' := by simp [character]
  map_mul' x y := by
    simp only [character, Prod.fst_mul, Prod.snd_mul, mul_zpow]
    ac_rfl

def cocharHom (b : Expo) : Rˣ →* T R where
  toFun := cochar b
  map_one' := by simp [cochar]
  map_mul' x y := by simp [cochar, mul_zpow]

end Coordinates

theorem unram_character (a : Expo) (q : HY.Parameter) :
    HY.unram q (Multiplicative.ofAdd a) = (character a q : ℂ) := by
  simp [HY.unram, character]

theorem char_injective : Function.Injective (character (R:=ℂ)) := by
  intro a b h
  have hd (w : Expo) : dot a w = dot b w := by
    let x := Units.mk0 (2:ℂ) two_ne_zero
    have e := congrFun h (cochar w x)
    rw [pairing, pairing] at e
    have H := congrArg (fun z : ℂˣ => ‖(z:ℂ)‖) e
    simp only [Units.val_zpow_eq_zpow_val, Complex.norm_zpow] at H
    exact (zpow_right_strictMono₀ (show 1 < ‖(x:ℂ)‖ by norm_num [x])).injective H
  exact bij.injective (LinearMap.ext hd)

end BKN.Five.Split
#print axioms BKN.Five.Split.based
#print axioms BKN.Five.Split.dominant
#print axioms BKN.Five.Split.pairing
#print axioms BKN.Five.Split.unram_character
#print axioms BKN.Five.Split.char_injective
