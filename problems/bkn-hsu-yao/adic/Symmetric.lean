/- Model ID: GPT-6 (exact ID unavailable)
Compare the five irreducible coordinate blocks with tensor coordinates. -/
import DualCone
import Normalization
import Mathlib.Tactic.Ring
noncomputable section
namespace BKN.Five.HY

/-- Use the unnormalized vector e_j ⊗ e_l + e_l ⊗ e_j. -/
def symmetric (i j k : Idx) (g : G) : F :=
  (g.1:F)^2 * (g.2.1 i.1 i.2 * g.2.1 j.1 j.2 +
    g.2.1 i.1 j.2 * g.2.1 j.1 i.2) * g.2.2 k.1 k.2

inductive Blocks : (G → F) → Prop where
  | z : Blocks (fun g => (g.1:F))
  | a (i : Idx) : Blocks (fun g => (g.1:F) * g.2.1 i.1 i.2)
  | b (j : Idx) : Blocks (fun g => (g.1:F)^2 * g.2.2 j.1 j.2)
  | ab (i j : Idx) : Blocks (fun g => (g.1:F)^2 * g.2.1 i.1 i.2 * g.2.2 j.1 j.2)
  | sym (i j k : Idx) : Blocks (symmetric i j k)

def blockRing : Subalgebra F regularRing where
  carrier := {v | Generated Blocks v.val}
  algebraMap_mem' c := Generated.const c
  add_mem' := Generated.add
  mul_mem' := Generated.mul

private lemma minor (a b c d : Fin 2) :
    ∃ r : F, ∀ A : SL, A a b * A c d - A a d * A c b = r := by
  have det (A : SL) : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    rw [← Matrix.det_fin_two, A.det_coe]
  by_cases h : a = c
  · subst c; exact ⟨0,fun A => by ring⟩
  by_cases k : b = d
  · subst d; exact ⟨0,fun A => by ring⟩
  have two (i j : Fin 2) (hne : i ≠ j) : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by omega
  rcases two a c h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases two b d k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨1,det⟩
  · exact ⟨-1,fun A => by refine Eq.trans ?_ (congrArg Neg.neg (det A)); ring⟩
  · exact ⟨-1,fun A => by refine Eq.trans ?_ (congrArg Neg.neg (det A)); ring⟩
  · exact ⟨1,fun A => by refine Eq.trans ?_ (det A); ring⟩

lemma tensor_to_block {u : Space → F} (h : BaseCoordinate u) :
    Generated Blocks (u ∘ project) := by
  cases h with
  | z => exact .coord Blocks.z
  | a i => exact .coord (Blocks.a i)
  | b j => exact .coord (Blocks.b j)
  | ab i j => exact .coord (Blocks.ab i j)
  | aab i j k =>
    obtain ⟨r,hr⟩ := minor i.1 i.2 j.1 j.2
    have eq : (fun g => (project g).2.2.2.2 i j k) = fun g : G =>
        (2:F)⁻¹ * (symmetric i j k g + r * ((g.1:F)^2 * g.2.2 k.1 k.2)) := by
      funext g
      rw [← hr g.2.1]
      dsimp only [project,symmetric]
      ring
    change Generated Blocks (fun g => (project g).2.2.2.2 i j k)
    exact eq.symm ▸ Generated.mul (Generated.const (2:F)⁻¹)
      ((Generated.coord (Blocks.sym i j k)).add
        ((Generated.const r).mul (Generated.coord (Blocks.b k))))

private lemma block_to_tensor {u : G → F} (h : Blocks u) :
    ∃ v, Generated BaseCoordinate v ∧ v ∘ project = u := by
  cases h with
  | z => exact ⟨_,.coord BaseCoordinate.z,rfl⟩
  | a i => exact ⟨_,.coord (BaseCoordinate.a i),rfl⟩
  | b j => exact ⟨_,.coord (BaseCoordinate.b j),rfl⟩
  | ab i j => exact ⟨_,.coord (BaseCoordinate.ab i j),rfl⟩
  | sym i j k =>
    refine ⟨_,(Generated.coord (BaseCoordinate.aab i j k)).add
      (.coord (BaseCoordinate.aab (i.1,j.2) (j.1,i.2) k)),funext fun g => ?_⟩
    dsimp only [Function.comp_apply, project, symmetric]
    ring

theorem block_eq : blockRing = projectedRing := by
  apply le_antisymm
  · intro v hv
    change Generated Blocks v.val at hv
    change ∃ u, Generated BaseCoordinate u ∧ u ∘ project = v.val
    generalize v.val = w at *
    induction hv with
    | coord h => exact block_to_tensor h
    | const c => exact ⟨_,.const c,rfl⟩
    | add _ _ x y =>
      obtain ⟨a,ha,rfl⟩ := x
      obtain ⟨b,hb,rfl⟩ := y
      exact ⟨_,ha.add hb,rfl⟩
    | mul _ _ x y =>
      obtain ⟨a,ha,rfl⟩ := x
      obtain ⟨b,hb,rfl⟩ := y
      exact ⟨_,ha.mul hb,rfl⟩
  · intro v hv
    obtain ⟨u,hu,he⟩ := hv
    change Generated Blocks v.val
    rw [← he]
    exact hu.pull project (fun _ h => tensor_to_block h)

attribute [local instance] regularDomain
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

/-- One normalization works for the five symmetric blocks and for
all tensor coefficients satisfying the dual inequalities. In the actual
fraction field of the block algebra no twist passes the Borel tests. -/
theorem counterexample :
    coneRing = blockRing ∧
    IsFractionRing blockRing (FractionRing regularRing) ∧
    IsIntegralClosure normalRing blockRing (FractionRing regularRing) ∧
    Topology.IsOpenEmbedding algebraMapPoint ∧ Set.range algebraMapPoint = groupLocus ∧
    ¬ Inclusion normalRing := by
  rw [block_eq]
  refine ⟨cone_eq, projectedFraction, normalization, openEmbedding_group, range_group, ?_⟩
  have H := no_cone_twist
  rw [cone_eq] at H
  exact H

end BKN.Five.HY
#print axioms BKN.Five.HY.block_eq
#print axioms BKN.Five.HY.counterexample
