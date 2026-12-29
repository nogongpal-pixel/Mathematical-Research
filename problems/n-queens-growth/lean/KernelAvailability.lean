import KernelEstimate
import WalkAverage

/-! # From the mass of usable histories to edge marginals

P is the survival numerator, with denominator coefficient. G/H controls
the normalizer on usable histories, E is a single absolute allowance in
units of the total path mass. Multiplying through by the common score
denominator cancels every edge-dependent normalization factor.
-/
namespace QueensGreedy
open QueensGeometry QueensOrient QueensWalk QueensChain
open QueensGrowth (steps loss)

variable {k i G H E : Nat} {c : Int} {f : Density k} {e : Cell}

def P (f : Density k) (c : Int) (i : Nat) (e : Cell) := (k-i)^2 * den f c i e

def normal (f : Density k) (c : Int) (i : Nat) (p : List Cell) :=
  total (boardMoves k c (stop f c) p) (score f c i)

def ceiling (f : Density k) (c : Int) (G i : Nat) :=
  G * (k*f.D) * (k-i)^2 * common f c i

def ready (f : Density k) (c : Int) (G H i : Nat) (p : List Cell) :=
  !stop f c p && decide (H * coefficient f * normal f c i p ≤ ceiling f c G i)

def usable (f : Density k) (c : Int) (G H i : Nat) (e : Cell) (p : List Cell) :=
  ready f c G H i p && decide (e ∈ boardMoves k c (stop f c) p)

def usableMass (f : Density k) (c : Int) (G H i : Nat) (e : Cell) :=
  acceptedMass (law f c) i (usable f c G H i e)

def selectedMass (f : Density k) (c : Int) (i : Nat) (e : Cell) :=
  eventMass (law f c).paths (law f c).weight i e

theorem usable_iff {p : List Cell} :
    usable f c G H i e p = true ↔ ready f c G H i p = true ∧
      e ∈ boardMoves k c (stop f c) p := by simp [usable]

theorem ready_iff {p : List Cell} :
    ready f c G H i p = true ↔ stop f c p = false ∧
      H * coefficient f * normal f c i p ≤ ceiling f c G i := by
  simp [ready]

theorem from_usable (f : Density k) (c : Int) (G H : Nat) (hi : i < steps k) (e : Cell) :
    usableMass f c G H i e * (H * coefficient f * score f c i e) ≤
    selectedMass f c i e * ceiling f c G i := by
  let r := boardRule k c (score f c) (stop f c) (score_pos f c)
  change acceptedMass (run (steps k) r) i _ * _ ≤
    eventMass (run (steps k) r).paths (run (steps k) r).weight i e * _
  refine transition_average hi _ (fun _ _ h => (usable_iff.mp h).2) ?_
  intro p hp h
  obtain ⟨hr,he⟩ := usable_iff.mp h
  have bound := (ready_iff.mp hr).2
  have len : (p.take i).length = i := by
    obtain ⟨x,_,eq,xe⟩ := (next_support hp hi).mp he
    have lt := (List.getElem?_eq_some_iff.mp xe).choose
    rw [← eq,List.length_take]
    omega
  change _ * total (boardMoves k c (stop f c) (p.take i)) (score f c (p.take i).length) ≤
    _ * score f c (p.take i).length e
  rw [len,Nat.mul_right_comm]
  exact Nat.mul_le_mul_right _ bound

structure AvailabilityBound (f : Density k) (c : Int) (G H E : Nat) : Prop where
  pos : 0 < G
  budget : steps k * total (edges k) f.w * E ≤ loss k * (law f c).mass * (k*f.D)
  live : ∀ i < steps k, ∀ e ∈ edges k,
    G * ((law f c).mass-E) * P f c i e ≤ H * coefficient f * usableMass f c G H i e

theorem selection_lower (h : AvailabilityBound f c G H E) (hi : i < steps k)
    (he : e ∈ edges k) :
    f.w e * ((law f c).mass-E) ≤ selectedMass f c i e * (k*f.D) := by
  have lt := Nat.lt_of_lt_of_le hi (show steps k ≤ k from Nat.sub_le _ _)
  have pos := Nat.mul_pos (Nat.mul_pos h.pos
    (Nat.pow_pos (show 0 < k-i by omega) (n := 2))) (common_pos f c i)
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ = (G * ((law f c).mass-E) * P f c i e) * score f c i e := by
      rw [P, Nat.mul_assoc _ ((k-i)^2 * den f c i e), Nat.mul_assoc _ (den f c i e),
          cleared f c i he]
      ac_rfl
    _ ≤ (H * coefficient f * usableMass f c G H i e) * score f c i e :=
      Nat.mul_le_mul_right _ (h.live i hi e he)
    _ = usableMass f c G H i e * (H * coefficient f * score f c i e) := by ac_rfl
    _ ≤ selectedMass f c i e * ceiling f c G i := from_usable f c G H hi e
    _ = _ := by unfold ceiling; ac_rfl

theorem deficit_at (h : AvailabilityBound f c G H E) (i : Nat) :
    total (grid k) (fun e => reference f i e * (law f c).mass -
        selectedMass f c i e * (k*f.D)) ≤
      if i < steps k then total (edges k) f.w * E else 0 := by
  by_cases hi : i < steps k
  · rw [if_pos hi,← total_mul,edges,QueensPadding.total_filter]
    apply total_le
    intro p hp
    by_cases ord : p.1 < p.2
    · have he : p ∈ edges k := List.mem_filter.mpr ⟨hp,decide_eq_true ord⟩
      have lower := selection_lower h hi he
      rw [Nat.mul_sub] at lower
      rw [reference,if_pos ⟨hi,he⟩,if_pos (decide_eq_true ord)]
      omega
    · have he : p ∉ edges k := fun v => ord (mem_edges.mp v).2
      simp [reference,he,ord]
  · simp [reference,hi,total_const]

theorem accuracy_of_availability (h : AvailabilityBound f c G H E) : Accuracy f c := by
  let short := fun i => decide (i < steps k)
  have count : ((List.range k).filter short).length ≤ steps k := by
    rw [← List.length_range (n := steps k)]
    exact size_bound (List.nodup_range.filter short)
      (fun _ hx => List.mem_range.mpr (of_decide_eq_true (List.mem_filter.mp hx).2))
  have avg : deficit k (law f c) (k*f.D) (reference f) ≤
      total (List.range k) (fun i => if short i then total (edges k) f.w * E else 0) := by
    apply total_le
    intro i _
    simpa only [short,decide_eq_true_eq] using deficit_at h i
  refine Nat.le_trans avg (Nat.le_trans ?_ h.budget)
  rw [← QueensPadding.total_filter,total_const,Nat.mul_assoc (steps k)]
  exact Nat.mul_le_mul_right _ count

#print axioms accuracy_of_availability
end QueensGreedy
