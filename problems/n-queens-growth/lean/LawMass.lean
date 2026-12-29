import KernelRule
import SwitchCover
import WalkTransition

/-!
# A lower bound on the integer mass of the stopped law

A concentration cover of all early terminations guarantees a full trace.
Consequently the possibly history-dependent monitor permits the first
step. Every real edge can then occur first in some positive-weight trace.
Counting just the edges across the two halves of the primary indices
gives k² distinct traces.
-/

namespace QueensGreedy
open QueensGeometry QueensOrient QueensChain QueensPerm QueensWalk QueensSwitch QueensAzuma
open QueensGrowth (steps width loss)

variable {k : Nat} {c : Int} {f : Density k}

theorem full_trace (early : EarlyCover (law f c).paths (law f c).weight k) :
    ∃ p ∈ (law f c).paths, p.length = steps k := by
  let L := law f c
  have spec := QueensWalk.board_spec k c (score f c) (stop f c) (score_pos f c)
  apply Classical.byContradiction
  intro none
  obtain ⟨events,size,valid,cover⟩ := early
  have bad : Concentrated L.paths L.weight (fun _ => true) k := by
    refine ⟨events,Nat.le_trans size (Nat.pow_le_pow_right (by omega) (by decide)),
      valid,fun p hp _ => cover p hp ?_⟩
    exact Nat.lt_of_le_of_ne (spec.len _ hp) (fun e => none ⟨p,hp,e⟩)
  have h := bad.rare spec.pos
  have all (xs : List (List Cell)) : xs.filter (fun _ => true) = xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih]
  rw [all] at h
  have pos : 0 < (L.paths.map L.weight).sum := spec.mass
  have le := Nat.le_of_mul_le_mul_left (Nat.le_trans h (Nat.le_of_eq (Nat.mul_one _).symm)) pos
  have w : 2 ≤ width k := by unfold width; omega
  have := Nat.mul_le_mul w w
  omega

private theorem horizon (hk : 4 ≤ k) : 0 < steps k := by
  have w : 2 ≤ width k := by unfold width; omega
  have h : loss k < k := Nat.div_lt_self (by omega) (Nat.lt_of_lt_of_le
    (by decide : 1 < 2*2) (Nat.mul_le_mul w w))
  unfold steps
  omega

theorem first_support (hk : 4 ≤ k)
    (early : EarlyCover (law f c).paths (law f c).weight k) :
    ∀ e ∈ edges k, ∃ q ∈ (law f c).paths, q[0]? = some e := by
  obtain ⟨p,hp,len⟩ := full_trace early
  have ht := horizon hk
  have first := board_step hp (List.getElem?_eq_getElem (show 0 < p.length by omega))
  intro e he
  let r := boardRule k c (score f c) (stop f c) (score_pos f c)
  have move : e ∈ r.moves (p.take 0) := mem_boardMoves.mpr ⟨first.1,he,by simp⟩
  obtain ⟨q,hq,_,head⟩ := (next_support (r := r) hp ht).mp move
  exact ⟨q,hq,head⟩

private def across (k : Nat) : List Cell :=
  (List.range k).flatMap fun i : Nat => (List.range k).map fun j : Nat =>
    ((i:Int)+1,(k:Int)+j+1)

private theorem across_nd (k : Nat) : (across k).Nodup := by
  refine List.pairwise_flatMap.mpr ⟨fun i _ =>
    List.pairwise_map.mpr (List.nodup_range.imp (fun {_ _} ne h =>
      ne (by have := (Prod.mk.inj h).2; omega))),List.nodup_range.imp ?_⟩
  intro i j ne x hx y hy eq
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
  have := (Prod.mk.inj eq).1
  omega

theorem law_mass (hk : 4 ≤ k)
    (early : EarlyCover (law f c).paths (law f c).weight k) :
    k^2 ≤ (law f c).mass := by
  let L := law f c
  have size : (across k).length = k^2 := by
    rw [across,flat_length _ (n := k) (fun _ _ => by simp),List.length_range,Nat.pow_two]
  have sub : ∀ e ∈ across k, e ∈ L.paths.map (nextAt 0) := by
    intro e he
    have h : e ∈ edges k := by
      obtain ⟨i,hi,he⟩ := List.mem_flatMap.mp he
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
      simp only [List.mem_range] at hi hj
      rw [mem_edges]
      unfold Valid
      dsimp only
      omega
    obtain ⟨q,hq,head⟩ := first_support hk early e h
    exact List.mem_map.mpr ⟨q,hq,by rw [nextAt,head]; rfl⟩
  have bound := size_bound (across_nd k) sub
  rw [size,List.length_map] at bound
  have spec := QueensWalk.board_spec k c (score f c) (stop f c) (score_pos f c)
  calc
    _ ≤ L.paths.length := bound
    _ = total L.paths (fun _ => 1) := by rw [total_const,Nat.mul_one]
    _ ≤ L.mass := total_le (fun p hp => spec.pos p hp)

#print axioms law_mass
end QueensGreedy
