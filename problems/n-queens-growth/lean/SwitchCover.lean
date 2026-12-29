import SwitchObserve
import BoardWalk

/-! The full-length failure event is covered by the two-sided tails
of at most (2k)²(T+1) adapted candidate counters. Early terminations
may be covered separately. -/

namespace QueensSwitch
open QueensGeometry QueensOrient QueensCompletion QueensAzuma QueensGrowth QueensPerm

variable {k : Nat} {c : Int} {ps : List (List Cell)} {w : List Cell → Nat}

def EarlyCover (ps : List (List Cell)) (w : List Cell → Nat) (k : Nat) : Prop :=
  ∃ events : List (Observation Cell), events.length ≤ (2*k+1)^4 ∧
    (∀ e ∈ events, Observation.Valid ps (8*width k) e) ∧
    ∀ p ∈ ps, p.length < steps k → ∃ e ∈ events, Observation.hit ps w e p

noncomputable def tests (k : Nat) (c : Int) (plan : Plan k) :=
  (grid k).flatMap fun a => (List.range (steps k+1)).map (observe k c plan a)

theorem tests_length (k : Nat) (c : Int) (plan : Plan k) :
    (tests k c plan).length ≤ (2*k+1)^4 := by
  have count : (grid k).length = (2*k)^2 := by
    have len : (QueensOrient.indices k).length = 2*k := by simp [QueensOrient.indices]
    unfold grid
    rw [flat_length _ (n := 2*k) (by intros; rw [List.length_map, len]),len,Nat.pow_two]
  unfold tests
  rw [flat_length _ (n := steps k+1) (by intros; simp),count]
  have ht : steps k+1 ≤ 2*k+1 := by have := step_sum k; omega
  refine Nat.le_trans (Nat.mul_le_mul ht (Nat.pow_le_pow_left (Nat.le_succ (2*k)) 2)) ?_
  rw [Nat.mul_comm,← Nat.pow_succ]
  exact Nat.pow_le_pow_right (by omega) (by decide)

theorem concentrated_of_drift (par : c=0 ∨ c=1) (plan : Plan k)
    (pack : ∀ p ∈ ps, Pack k c p) (len : ∀ p ∈ ps, p.length ≤ steps k)
    (pos : ∀ p ∈ ps, 0 < w p) (drift : Drift ps w k c plan) (early : EarlyCover ps w k) :
    Concentrated ps w (fun p => !QueensWalk.keep k c p) k := by
  obtain ⟨events,few,good,stop⟩ := early
  refine ⟨events ++ tests k c plan,?_,List.forall_mem_append.mpr ⟨good,?_⟩,?_⟩
  · rw [List.length_append,Nat.pow_succ _ 4]
    refine Nat.le_trans (Nat.add_le_add few (tests_length k c plan)) ?_
    rw [← Nat.two_mul,Nat.mul_comm 2 ((2*k+1)^4)]
    exact Nat.mul_le_mul_left _ (by have := plan.kp; omega)
  · intro e he
    obtain ⟨a,_,u⟩ := List.mem_flatMap.mp he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp u
    exact observe_valid par pack plan a i
  · intro p hp fail
    by_cases short : p.length < steps k
    · obtain ⟨e,he,hit⟩ := stop p hp short
      exact ⟨e,List.mem_append.mpr (.inl he),hit⟩
    have size := Nat.le_antisymm (len p hp) (Nat.le_of_not_lt short)
    apply Classical.byContradiction
    intro miss
    have rich := rich_of_quiet plan pos drift hp (pack p hp) size (by
      intro a ha i hi hit
      exact miss ⟨observe k c plan a i,List.mem_append.mpr (.inr (List.mem_flatMap.mpr
        ⟨a,ha,List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩⟩)),hit⟩)
    have yes := QueensWalk.keep_iff.mpr ⟨size,rich⟩
    simp only [yes,Bool.not_true,Bool.false_eq_true] at fail

#print axioms concentrated_of_drift
end QueensSwitch
