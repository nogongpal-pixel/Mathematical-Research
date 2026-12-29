import Std

/-!
# Central insertion for quarter-turn symmetric N-queens solutions

Jeongmu Ryu

The accompanying research note proves an exact criterion for this particular
construction. The 12-queen input is from Hexagon 2612.08091v1, Problem 18,
page 37. The criterion does not decide the existence question in that problem.
The formalization was developed with OpenAI Codex.

## 90도 회전대칭 N-퀸 해의 중앙 삽입

Lean 4.19.0, 표준 라이브러리만 사용한다.
좌표는 1부터 시작하는 (행, 열)이다. 각 퀸의 위치를 리스트에 한 번씩 적는다.
주정리 `insertion_iff`는 모든 짝수 크기에 대한 필요충분조건이다.
12×12 예시의 출처는 https://hexagonmath.org/pdf/2612.08091v1#page=37 이다.

직접 검사하려면 이 파일이 있는 폴더에서 `lean QueensInsertion.lean`을 실행한다.
`Solution`은 판의 크기, 칸의 범위, 90도 회전대칭, 비공격성을 모두 검사한다.
`Risk`는 확대 전의 두 좌표만으로 판별하는 조건이다.
`not_always`는 모든 해를 이 방법으로 옮길 수 있다는 주장을 반박한다.
-/
namespace Queens

abbrev Cell := Int × Int

def gap (x y : Int) : Nat := (x - y).natAbs

abbrev Separate (p q : Cell) : Prop :=
  p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ gap p.1 q.1 ≠ gap p.2 q.2

abbrev Inside (n : Int) (p : Cell) : Prop :=
  1 ≤ p.1 ∧ p.1 ≤ n ∧ 1 ≤ p.2 ∧ p.2 ≤ n

abbrev Fits (n : Int) (qs : List Cell) : Prop :=
  (qs.length : Int) = n ∧ ∀ p ∈ qs, Inside n p

def turn (n : Int) (p : Cell) : Cell := (p.2, n + 1 - p.1)

abbrev Symmetric (n : Int) (qs : List Cell) : Prop :=
  ∀ p ∈ qs, turn n p ∈ qs

/-- n개의 퀸이 모두 판 위에 있고 서로 공격하지 않으며 90도 회전에 닫혀 있다.
    같은 칸이 두 번 나오면 Separate가 거짓이 되므로 중복도 금지된다. -/
abbrev Solution (n : Int) (qs : List Cell) : Prop :=
  Fits n qs ∧ Symmetric n qs ∧ qs.Pairwise Separate

def shift (m x : Int) : Int := if x ≤ m then x else x + 1

def move (m : Int) (p : Cell) : Cell := (shift m p.1, shift m p.2)

def center (m : Int) : Cell := (m + 1, m + 1)

def enlarge (m : Int) (qs : List Cell) : List Cell :=
  center m :: qs.map (move m)

/-- x와 y 사이에 새 줄이 들어가는가? -/
abbrev Crosses (m x y : Int) : Prop :=
  (x ≤ m ∧ m < y) ∨ (y ≤ m ∧ m < x)

/-- 원래 간격이 정확히 1 차이 나고, 짧은 쪽에만 새 줄이 들어간다. -/
abbrev Risk (m : Int) (p q : Cell) : Prop :=
  (Crosses m p.1 q.1 ∧ ¬ Crosses m p.2 q.2 ∧ gap p.2 q.2 = gap p.1 q.1 + 1) ∨
  (Crosses m p.2 q.2 ∧ ¬ Crosses m p.1 q.1 ∧ gap p.1 q.1 = gap p.2 q.2 + 1)

variable {m : Int} {qs : List Cell} {p q : Cell}

theorem fits_enlarge (h : Fits (2 * m) qs) : Fits (2 * m + 1) (enlarge m qs) := by
  simp only [Fits, enlarge, List.length_cons, List.length_map, Int.natCast_succ,
    List.forall_mem_cons, List.forall_mem_map, h.1, true_and]
  have hn := h.1
  constructor
  · unfold Inside center
    omega
  · intro p hp
    have hi := h.2 p hp
    simp only [Inside, move, shift]
    (repeat' split) <;> omega

theorem move_turn (m : Int) (p : Cell) :
    turn (2 * m + 1) (move m p) = move m (turn (2 * m) p) := by
  simp only [turn, move, shift, Prod.mk.injEq, true_and]
  (repeat' split) <;> omega

theorem center_turn (m : Int) : turn (2 * m + 1) (center m) = center m := by
  simp only [turn, center, Prod.mk.injEq, true_and]
  omega

theorem symmetric_enlarge (h : Symmetric (2 * m) qs) :
    Symmetric (2 * m + 1) (enlarge m qs) := by
  simp only [Symmetric, enlarge, List.forall_mem_cons, List.forall_mem_map, center_turn, move_turn]
  exact ⟨List.mem_cons_self, fun p hp => List.mem_cons_of_mem _ (List.mem_map_of_mem (h p hp))⟩

/-- 서로 다른 두 퀸은 리스트에서 앞뒤 순서와 무관하게 행과 열이 다르다. -/
theorem distinct_lines (hs : qs.Pairwise Separate) (hp : p ∈ qs) (hq : q ∈ qs) :
    p = q ∨ (p.1 ≠ q.1 ∧ p.2 ≠ q.2) :=
  List.Pairwise.forall_of_forall_of_flip
    (R := fun a b : Cell => a = b ∨ (a.1 ≠ b.1 ∧ a.2 ≠ b.2))
    (fun _ _ => Or.inl rfl)
    (hs.imp fun h => Or.inr ⟨h.1, h.2.1⟩)
    (hs.imp fun h => Or.inr ⟨Ne.symm h.1, Ne.symm h.2.1⟩) hp hq

/-- 원래 퀸과 그 90도 회전상을 비교하면 두 중심 대각선 모두 비어 있다. -/
theorem center_safe (h : Solution (2 * m) qs) (hp : p ∈ qs) :
    Separate (center m) (move m p) := by
  have e := distinct_lines h.2.2 hp (h.2.1 p hp)
  simp only [turn, Prod.ext_iff] at e
  simp only [Separate, center, move, shift, gap]
  (repeat' split) <;> omega

theorem shift_ne (m : Int) {x y : Int} (h : x ≠ y) :
    shift m x ≠ shift m y := by
  unfold shift
  (repeat' split) <;> omega

theorem gap_shift (m x y : Int) :
    gap (shift m x) (shift m y) = gap x y + (if Crosses m x y then 1 else 0) := by
  unfold gap shift
  (repeat' split) <;> omega

/-- 한 쌍에 대한 판정. 행과 열은 겹치지 않으므로 대각선만 살핀다. -/
theorem pair_iff (m : Int) (hpq : Separate p q) :
    Separate (move m p) (move m q) ↔ ¬ Risk m p q := by
  simp only [Separate, move, and_iff_right (shift_ne m hpq.1), and_iff_right (shift_ne m hpq.2.1),
    gap_shift, Risk]
  have hgap := hpq.2.2
  (repeat' split) <;> omega

/-- 주정리. 새 판이 해가 될 필요충분조건은 위험한 쌍이 하나도 없는 것이다. -/
theorem insertion_iff (h : Solution (2 * m) qs) :
    Solution (2 * m + 1) (enlarge m qs) ↔ qs.Pairwise (fun a b => ¬ Risk m a b) := by
  rw [Solution, and_iff_right (fits_enlarge h.1), and_iff_right (symmetric_enlarge h.2.1),
    enlarge, List.pairwise_cons, List.forall_mem_map, List.pairwise_map]
  exact (and_iff_right (fun _ hp => center_safe h hp)).trans
    ⟨fun ok => (h.2.2.and ok).imp fun e => (pair_iff m e.1).mp e.2,
     fun ok => (h.2.2.and ok).imp fun e => (pair_iff m e.1).mpr e.2⟩

/- 구체적인 예시. 이 절에서는 Lean 커널이 유한한 명제를 직접 계산한다. -/
def board12 : List Cell :=
  [(1,5), (2,3), (3,11), (4,6), (5,12), (6,9),
   (7,4), (8,1), (9,7), (10,2), (11,10), (12,8)]

def board4 : List Cell := [(1,2), (2,4), (3,1), (4,3)]

theorem valid12 : Solution 12 board12 := by decide +kernel

theorem collision12 :
    (1,5) ∈ board12 ∧ (6,9) ∈ board12 ∧
    move 6 (1,5) = (1,5) ∧ move 6 (6,9) = (6,10) ∧
    Risk 6 (1,5) (6,9) ∧ ¬ Separate (1,5) (6,10) := by decide +kernel

theorem failed13 : ¬ Solution 13 (enlarge 6 board12) := by decide +kernel

theorem symmetric13 : Symmetric 13 (enlarge 6 board12) := by decide +kernel

theorem success4 : Solution 4 board4 ∧ Solution 5 (enlarge 2 board4) := by decide +kernel

/-- 중앙 삽입법이 모든 짝수 크기의 해에 성공한다는 추측의 반례. -/
theorem not_always :
    ¬ (∀ (k : Int) (ps : List Cell), Solution (2 * k) ps →
      Solution (2 * k + 1) (enlarge k ps)) :=
  fun claim => failed13 (claim 6 board12 valid12)

/-- 실패의 원인은 선택한 확대법이다. 13×13에는 별도의 해가 있다. -/
def board13 : List Cell :=
  [(1,3), (2,8), (3,13), (4,5), (5,10), (6,2), (7,7),
   (8,12), (9,4), (10,9), (11,1), (12,6), (13,11)]

theorem valid13 : Solution 13 board13 := by decide +kernel

end Queens
