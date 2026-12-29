import SurvivalScale
import LawMass

/-! The exceptional probabilities are now charged to early stopping.
The constants here are common to all edges and times. -/
namespace QueensGreedy
open QueensSwitch QueensWalk QueensGrowth QueensGeometry QueensOrient
variable {k : Nat} {c : Int} {f : Density k}

theorem bad_rare (early : EarlyCover (law f c).paths (law f c).weight k)
    {G H i : Nat} (hi : i < steps k)
    (live : ∀ p ∈ (law f c).paths, i < p.length → ready f c G H i (p.take i)) :
    badMass f c G H i * k^2 ≤ (law f c).mass := by
  apply early_mass early (bad := fun p => !ready f c G H i (p.take i))
  intro p hp h
  by_cases z : i < p.length
  · simp [live p hp z] at h
  omega

theorem accuracy_from_paths (hc : c=0 ∨ c=1) (hk : 4 ≤ k) (hw : 8 ≤ width k)
    (size : width k ^ 20 ≤ k) (hs : Strict f c)
    (early : EarlyCover (law f c).paths (law f c).weight k)
    (live : ∀ p ∈ (law f c).paths, ∀ i < p.length,
      ready f c (width k ^ 4+1) (width k ^ 4) i (p.take i))
    (hz : Hazard f c (width k ^ 4+1) (width k ^ 4)
      (fun _ => tolerance (width k) k (law f c).mass)) : Accuracy f c := by
  apply accuracy_of_survival (G := width k ^ 4+1) (H := width k ^ 4)
    (E := allowance (width k) (law f c).mass)
    (δ := fun _ => tolerance (width k) k (law f c).mass)
  refine ⟨Nat.succ_pos _,total_budget hc hw size hs _,hz,?_⟩
  intro i hi e _
  apply absorb_errors hw size (law_mass hk early) (capacity hs hi e)
  exact accumulate_tol (auxiliary hw size (by decide : 12 ≤ 20))
    (Nat.lt_of_lt_of_le hi (Nat.sub_le _ _))
    (badMass f c (width k ^ 4+1) (width k ^ 4))
    (fun j hj => bad_rare early (Nat.lt_of_le_of_lt hj hi) (fun p hp => live p hp j))

theorem rare_from_paths (hc : c=0 ∨ c=1) (plan : Plan k)
    (early : EarlyCover (law f c).paths (law f c).weight k)
    (drift : Drift (law f c).paths (law f c).weight k c plan) : Rare f c := by
  have spec := QueensWalk.board_spec k c _ (stop f c) (score_pos f c)
  exact (concentrated_of_drift hc plan (fun _ hp => board_pack hp) spec.len
    spec.pos drift early).rare spec.pos

#print axioms accuracy_from_paths
#print axioms rare_from_paths
end QueensGreedy
