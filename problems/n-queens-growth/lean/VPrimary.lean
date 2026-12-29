import Observable

/-!
# Remaining primary indices and normalization

A pack of i edges has exactly 2(k-i) free primaries. Each legal
continuation contributes its score once to each of two such indices.
Consequently a uniform absolute bound for the primary observations
also controls the total normalized score.
-/
namespace QueensV
open QueensGeometry QueensOrient QueensGreedy QueensWalk QueensSwitch QueensChain QueensMass
open QueensCompletion (Pack)
open QueensTrack (Path)

variable {k : Nat} {c j : Int} {p : Path} {e : Cell}

def remaining (k : Nat) (p : Path) : List Int :=
  (indices k).filter (fun j => decide (j ∉ QueensCompletion.indices p))

theorem mem_remaining :
    j ∈ remaining k p ↔ j ∈ indices k ∧ ∀ e ∈ p, ¬Primary e j := by
  simp [remaining,QueensCompletion.mem_indices]

theorem remaining_length (pack : Pack k c p) :
    (remaining k p).length = 2*(k-p.length) := by
  let used := QueensCompletion.indices p
  have nd : (used ++ remaining k p).Nodup := by
    refine List.pairwise_append.mpr ⟨QueensCompletion.pack_nodup pack,
      (nd_indices k).filter _,?_⟩
    intro x hx y hy eq
    subst y
    exact of_decide_eq_true (List.mem_filter.mp hy).2 hx
  have same : ∀ i, i ∈ used ++ remaining k p ↔ i ∈ indices k := by
    intro i
    rw [List.mem_append]
    constructor
    · rintro (u|v)
      · obtain ⟨a,ha,ia⟩ := QueensCompletion.mem_indices.mp u
        have h := pack.bounds a ha
        apply mem_indices.mpr
        unfold Primary at ia
        unfold Valid at h
        omega
      exact (mem_remaining.mp v).1
    · intro hi
      by_cases h : i ∈ used
      · exact Or.inl h
      exact Or.inr (List.mem_filter.mpr ⟨hi,decide_eq_true h⟩)
  have eq := Nat.le_antisymm (size_bound nd (fun _ h => (same _).mp h))
    (size_bound (nd_indices k) (fun _ h => (same _).mpr h))
  rw [List.length_append,indices_length] at eq
  unfold used at eq
  rw [QueensCompletion.length_indices] at eq
  omega

theorem move_ends (he : e ∈ moves k c p) :
    e.1 ∈ remaining k p ∧ e.2 ∈ remaining k p := by
  obtain ⟨_,edge,ok⟩ := mem_boardMoves.mp he
  obtain ⟨l,r⟩ := mem_grid.mp (List.mem_filter.mp edge).1
  exact ⟨mem_remaining.mpr ⟨l,fun a ha h => (ok a ha).1 _ h (.inl rfl)⟩,
    mem_remaining.mpr ⟨r,fun a ha h => (ok a ha).1 _ h (.inr rfl)⟩⟩

theorem sum_remaining (k : Nat) (c : Int) (p : Path) (w : Cell → Nat) :
    total (remaining k p) (primaryScore (moves k c p) w) = total (moves k c p) w * 2 := by
  unfold primaryScore
  rw [interchange,← total_mul]
  apply total_eq
  intro x hx
  let ends := [x.1,x.2]
  have valid := (mem_edges.mp (mem_boardMoves.mp hx).2.1).1
  have nd : ends.Nodup := by simpa [ends] using valid.2.2.2.2
  have sub : ∀ j ∈ ends, j ∈ remaining k p := by
    intro j hj
    simp only [ends,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl
    · exact (move_ends hx).1
    exact (move_ends hx).2
  calc
    _ = total (remaining k p) (fun j => hits ends j * w x) := by
      apply total_eq
      intro j _
      have hit : j ∈ ends ↔ Primary x j := by simp [ends,Primary]
      by_cases h : Primary x j
      · rw [if_pos h,hits_eq nd (hit.mpr h),Nat.one_mul]
      · rw [if_neg h,no_hit (fun hj => h (hit.mp hj)),Nat.zero_mul]
    _ = _ := by
      have rem : (remaining k p).Nodup := (nd_indices k).filter _
      rw [total_mul,total_hits_subset rem sub,Nat.mul_comm]
      rfl

theorem total_left {α : Type} (X : List α) (n : Nat) (g : α → Nat) :
    total X (fun x => n * g x) = n * total X g := by
  rw [Nat.mul_comm n,← total_mul]
  exact total_eq (fun _ _ => Nat.mul_comm _ _)

theorem normalize_remaining {a M E : Nat} (pack : Pack k c p) (short : p.length < k)
    (w : Cell → Nat)
    (bound : ∀ j ∈ remaining k p,
      ((a*((k-p.length)*primaryScore (moves k c p) w j) : Nat) : Int) - M ≤ (E:Int) ∧
      (M:Int) - ((a*((k-p.length)*primaryScore (moves k c p) w j) : Nat) : Int) ≤ (E:Int)) :
    M ≤ a * total (moves k c p) w + E ∧ a * total (moves k c p) w ≤ M + E := by
  let R := 2*(k-p.length)
  let F := fun j => a*((k-p.length)*primaryScore (moves k c p) w j)
  have pos : 0 < R := by unfold R; omega
  have eq : total (remaining k p) F = R*(a*total (moves k c p) w) := by
    unfold F R
    rw [total_left,total_left,sum_remaining]
    ac_rfl
  have low : total (remaining k p) (fun _ => M) ≤
      total (remaining k p) (fun j => F j + E) := by
    apply total_le
    intro j hj
    have h := (bound j hj).2
    unfold F
    omega
  have high : total (remaining k p) F ≤ total (remaining k p) (fun _ => M+E) := by
    apply total_le
    intro j hj
    have h := (bound j hj).1
    unfold F
    omega
  rw [total_add,total_const,total_const,remaining_length pack,eq] at low
  rw [eq,total_const,remaining_length pack] at high
  constructor
  · apply Nat.le_of_mul_le_mul_left _ pos
    rw [Nat.mul_add]
    exact low
  · exact Nat.le_of_mul_le_mul_left high pos
end QueensV
