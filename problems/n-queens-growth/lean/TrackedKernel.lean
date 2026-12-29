import TrackingGuard
import SwitchLocal
import SurvivalTotal

/-! # Simultaneous tracking and switch guards

The numerical scores are unchanged by installing the two monitors.
Passing them ensures both the vertex hazard estimates and the local
drift bound for the switch counts. A single early-stopping estimate
for the resulting law therefore suffices for both uses.
-/
namespace QueensGreedy
open QueensGeometry QueensWalk QueensSwitch QueensGrowth

variable {k : Nat} {c : Int} {f : Density k} {plan : Plan k}

def guarded (f : Density k) (c : Int) (plan : Plan k) : Density k :=
  {f with monitor := fun p => tracking f c p || !checkLocal k c (score f c) plan p}

theorem guarded_tracking (f : Density k) (c : Int) (plan : Plan k) (p : List Cell)
    (h : (guarded f c plan).monitor p = false) :
    tracking (guarded f c plan) c p = false := by
  change tracking f c p = false
  simp only [guarded,Bool.or_eq_false_iff] at h
  exact h.1

theorem guarded_local (f : Density k) (c : Int) (plan : Plan k) (p : List Cell)
    (h : stop (guarded f c plan) c p = false) :
    Local k c (score (guarded f c plan) c) plan p := by
  have hm := monitor_clear h
  simp only [guarded,Bool.or_eq_false_iff,Bool.not_eq_false'] at hm
  exact (checkLocal_iff k c (score f c) plan p).mp hm.2

theorem guarded_estimates (hc : c=0 ∨ c=1) (hk : 4 ≤ k) (hw : 8 ≤ width k)
    (size : width k ^ 20 ≤ k) (hs : Strict f c)
    (early : EarlyCover (law (guarded f c plan) c).paths (law (guarded f c plan) c).weight k) :
    Accuracy (guarded f c plan) c ∧ Rare (guarded f c plan) c := by
  have strict : Strict (guarded f c plan) c := hs
  have guard := guarded_tracking f c plan
  have hits := tracking_vertices (by omega) size (law_mass hk early) strict guard
  have drift := drift_of_local (score_pos (guarded f c plan) c) (guarded_local f c plan)
  exact ⟨accuracy_from_paths hc hk hw size strict early
    (fun _ hp _ hi => tracking_ready guard hp hi) (hazard_of_vertices hits),
    rare_from_paths hc plan early drift⟩

#print axioms guarded_estimates
end QueensGreedy
