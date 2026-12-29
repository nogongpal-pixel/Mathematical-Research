import Conditions
import QueensInsertion

/-!
# 짝짓기에서 90도 회전대칭 퀸 해로

m = 2k로 둔다. 짝 (a,b)마다 왼쪽 위 사분면의 (m+1-a,m+1-b)와
그 세 회전상을 놓는다. g = 0이면 원래 판이고, g = 1이면 중앙에
행과 열을 삽입한 판이다. 새 중앙 퀸은 마지막에 enlarge로 추가한다.
-/

namespace Queens

private def origin (m : Int) (p : Edge) : Cell :=
  (m + 1 - p.1, m + 1 - p.2)

private def orbit (n : Int) (a : Cell) : List Cell :=
  [a, turn n a, turn n (turn n a), turn n (turn n (turn n a))]

private def board (m g : Int) (ps : List Edge) : List Cell :=
  ps.flatMap fun p => orbit (2 * m + g) (origin m p)

variable {k : Nat} {p q : Edge} {a b : Cell} {ps : List Edge}

private theorem separated (r : a.1 ≠ b.1) (c : a.2 ≠ b.2)
    (diff : a.1 - a.2 ≠ b.1 - b.2) (sum : a.1 + a.2 ≠ b.1 + b.2) :
    Separate a b := by
  refine ⟨r, c, ?_⟩
  unfold gap
  omega

private theorem rotated (n : Int) (h : Separate a b) :
    Separate (turn n a) (turn n b) := by
  simp only [Separate, turn, gap] at h ⊢
  omega

private theorem turn_four (n : Int) (a : Cell) :
    turn n (turn n (turn n (turn n a))) = a := by
  simp only [turn, Prod.ext_iff]
  omega

private theorem closed_orbit (n : Int) (a : Cell) : Symmetric n (orbit n a) := by
  simp [Symmetric, orbit, List.forall_mem_cons, turn_four]

-- 두 짝의 비교에서는 한쪽 퀸만 고정하면 네 경우가 남는다.
-- 각 경우에 필요한 조건만 남겨 산술 검사의 분기 수를 줄인다.
private theorem seed_safe (m g : Int) (hg : g = 0 ∨ g = 1)
    (hp : Valid k p) (hq : Valid k q) (ok : Compatible p q) :
    ∀ b ∈ orbit (2 * m + g) (origin m q), Separate (origin m p) b := by
  simp [orbit, List.forall_mem_cons]
  simp only [Valid] at hp hq
  obtain ⟨ac, ad, bc, bd, dd, ss, ds, sd, ds1, sd1⟩ := ok
  refine ⟨?_, ?_, ?_, ?_⟩
  case' refine_1 => clear hg ad bc ds sd ds1 sd1
  case' refine_2 => clear ac bc bd dd ss ds ds1
  case' refine_3 => clear ac ad bc bd dd ss ds sd ds1 sd1
  case' refine_4 => clear ac ad bd dd ss sd sd1
  all_goals apply separated
  all_goals simp only [turn, origin]
  all_goals omega

private theorem rotate_safe {n : Int}
    (h : ∀ c ∈ orbit n b, Separate a c) :
    ∀ c ∈ orbit n b, Separate (turn n a) c := by
  simp [orbit, List.forall_mem_cons] at h ⊢
  exact ⟨turn_four n b ▸ rotated n h.2.2.2, rotated n h.1,
    rotated n h.2.1, rotated n h.2.2.1⟩

private theorem different_orbits (m g : Int) (hg : g = 0 ∨ g = 1)
    (hp : Valid k p) (hq : Valid k q) (ok : Compatible p q) :
    ∀ a ∈ orbit (2 * m + g) (origin m p), ∀ b ∈ orbit (2 * m + g) (origin m q), Separate a b := by
  have start := seed_safe m g hg hp hq ok
  exact List.forall_mem_cons.mpr ⟨start,
    List.forall_mem_cons.mpr ⟨rotate_safe start,
      List.forall_mem_cons.mpr ⟨rotate_safe (rotate_safe start),
        List.forall_mem_cons.mpr ⟨rotate_safe (rotate_safe (rotate_safe start)),
          List.forall_mem_nil _⟩⟩⟩⟩

private theorem same_orbit (m g : Int) (hg : g = 0 ∨ g = 1) (hp : Valid k p) :
    (orbit (2 * m + g) (origin m p)).Pairwise Separate := by
  simp [orbit, List.pairwise_cons, List.forall_mem_cons]
  simp only [Valid, turn, origin] at hp ⊢
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  all_goals apply separated
  all_goals omega

private theorem all_separate (m g : Int) (hg : g = 0 ∨ g = 1)
    (val : ∀ p ∈ ps, Valid k p) (ok : ps.Pairwise Compatible) :
    (board m g ps).Pairwise Separate := by
  exact List.pairwise_flatMap.mpr
    ⟨fun _ hp => same_orbit m g hg (val _ hp),
     ok.imp_of_mem fun hp hq h => different_orbits m g hg (val _ hp) (val _ hq) h⟩

private theorem inside_orbit (hp : Valid k p) :
    ∀ a ∈ orbit (2 * (2 * (k : Int)) + 0) (origin (2 * (k : Int)) p), Inside (2 * (2 * (k : Int))) a := by
  simp [orbit, List.forall_mem_cons, Inside, turn, origin, Valid] at hp ⊢
  omega

private theorem board_length (m g : Int) (ps : List Edge) :
    (board m g ps).length = 4 * ps.length := by
  simp [board, List.length_flatMap, orbit, List.map_const', Nat.mul_comm]

private theorem board_symmetry (m : Int) (ps : List Edge) :
    Symmetric (2 * m) (board m 0 ps) := by
  simp only [Symmetric, board, List.forall_mem_flatMap, Int.add_zero]
  exact fun a ha b hb => List.mem_flatMap.mpr
    ⟨a, ha, closed_orbit (2 * m) (origin m a) b hb⟩

private theorem seed_fixed (m : Int) (hp : Valid k p) :
    move m (origin m p) = origin m p := by
  simp only [move, shift, origin, Prod.mk.injEq, Valid] at hp ⊢
  exact ⟨if_pos (by omega), if_pos (by omega)⟩

private theorem move_orbit (hp : Valid k p) :
    (orbit (2 * (2 * (k : Int)) + 0) (origin (2 * (k : Int)) p)).map (move (2 * (k : Int))) =
      orbit (2 * (2 * (k : Int)) + 1) (origin (2 * (k : Int)) p) := by
  simp only [orbit, Int.add_zero, List.map_cons, List.map_nil, ← move_turn]
  rw [seed_fixed _ hp]

private theorem move_board (val : ∀ p ∈ ps, Valid k p) :
    (board (2 * (k : Int)) 0 ps).map (move (2 * (k : Int))) = board (2 * (k : Int)) 1 ps := by
  rw [board, board, List.map_flatMap, List.flatMap_def, List.flatMap_def]
  exact congrArg List.flatten (List.map_congr_left fun p hp => move_orbit (val p hp))

private theorem base_solution (len : ps.length = k)
    (val : ∀ p ∈ ps, Valid k p) (ok : ps.Pairwise Compatible) :
    Solution (2 * (2 * (k : Int))) (board (2 * (k : Int)) 0 ps) := by
  refine ⟨⟨?_, List.forall_mem_flatMap.mpr fun p hp => inside_orbit (val p hp)⟩,
    board_symmetry _ _, all_separate _ 0 (Or.inl rfl) val ok⟩
  rw [board_length, len]
  omega

/-- 유효한 짝 k개가 서로 호환되면 원래 판과 중앙 삽입 후의 판이 모두 해이다. -/
theorem matching_solution {k : Nat} (ps : List Edge) (len : ps.length = k)
    (val : ∀ p ∈ ps, Valid k p) (ok : ps.Pairwise Compatible) :
    ∃ qs, Solution (4 * (k : Int)) qs ∧ Solution (4 * (k : Int) + 1) (enlarge (2 * (k : Int)) qs) := by
  have base := base_solution len val ok
  rw [show 4 * (k : Int) = 2 * (2 * (k : Int)) from (Int.mul_assoc 2 2 (k : Int))]
  refine ⟨_, base, (insertion_iff base).mpr ?_⟩
  have moved := all_separate (2 * (k : Int)) 1 (Or.inr rfl) val ok
  rw [← move_board val, List.pairwise_map] at moved
  exact (base.2.2.and moved).imp fun h => (pair_iff _ h.1).mp h.2

end Queens
