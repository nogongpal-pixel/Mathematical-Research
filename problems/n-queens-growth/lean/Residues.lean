import Count

/-!
# Quarter-turn invariance at an arbitrary board size

On the positive rows a queen in row x pairs x with the absolute value
of her column. A quarter turn (or three turns) witnesses the reverse
pair, and a fixed point would put two queens in one row. Thus the
number of positive rows is even, including for the empty board.
-/

namespace QueensGeometry

def AxisN (n : Nat) (x : Int) : Prop :=
  ∃ i : Int, 1 ≤ i ∧ i ≤ (n:Int) ∧ x = 2*i - ((n:Int) + 1)

structure BoardN (n : Nat) (Q : Config) : Prop where
  inside : ∀ a, Q a → AxisN n a.1 ∧ AxisN n a.2
  cover : ∀ x, AxisN n x → ∃ a, Q a ∧ a.1 = x
  closed : ∀ a, Q a → Q (turn a)
  rows : UniqueLine Q row
  diagonals : UniqueLine Q diag

variable {k n : Nat} {c x : Int} {Q : Config}

theorem boardN_iff (size : (n:Int) = order k c) : BoardN n Q ↔ Board k c Q := by
  have axis : AxisN n = Axis k c := by
    funext x
    unfold AxisN Axis
    rw [size]
  constructor
  · intro h
    exact ⟨axis ▸ h.inside,axis ▸ h.cover,h.closed,h.rows,h.diagonals⟩
  · intro h
    exact ⟨axis.symm ▸ h.inside,axis.symm ▸ h.cover,h.closed,h.rows,h.diagonals⟩

private def positiveRows (n : Nat) : List Int :=
  (List.range (n/2)).map fun (i : Nat) => 2*(i:Int) + 1 + (n:Int)%2

private theorem nd_positiveRows (n : Nat) : (positiveRows n).Nodup := by
  apply List.pairwise_map.mpr
  exact List.nodup_range.imp fun {_ _} ne eq => ne (by omega)

private theorem mem_positiveRows :
    x ∈ positiveRows n ↔ 0 < x ∧ AxisN n x := by
  simp only [positiveRows, List.mem_map, List.mem_range, AxisN]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨by omega, (n:Int)/2 + 1 + (n:Int)%2 + i, by omega⟩
  · rintro ⟨pos,j,lo,hi,rfl⟩
    exact ⟨((2*j - ((n:Int)+1) - 1)/2).toNat, by omega⟩

/-- Delete a pair at a time. The relation needs to be functional only,
since the coverage hypothesis explicitly witnesses the reverse pair. -/
private theorem paired_even (R : Int → Int → Prop)
    (unique : ∀ x y z, R x y → R x z → y = z)
    (L : List Int) (nd : L.Nodup)
    (paired : ∀ x ∈ L, ∃ y ∈ L, x ≠ y ∧ R x y ∧ R y x) :
    L.length % 2 = 0 := by
  generalize size : L.length = m
  induction m using Nat.strongRecOn generalizing L with
  | ind m ih =>
    cases L with
    | nil => simp only [List.length_nil] at size; omega
    | cons x xs =>
      obtain ⟨y,hy,ne,xy,yx⟩ := paired x (List.mem_cons_self)
      have ys : y ∈ xs := (List.mem_cons.mp hy).resolve_left (Ne.symm ne)
      obtain ⟨notin,ns⟩ := List.nodup_cons.mp nd
      have len := List.length_erase_of_mem ys
      have pos := List.length_pos_of_mem ys
      simp only [List.length_cons] at size
      have even := ih (xs.erase y).length (by omega) _ (ns.erase y) (by
        intro z hz
        obtain ⟨zy,zs⟩ := ns.mem_erase_iff.mp hz
        obtain ⟨w,hw,zw,r,s⟩ := paired z (List.mem_cons_of_mem _ zs)
        have wx : w ≠ x := by
          rintro rfl
          exact zy (unique _ _ _ s xy)
        have wy : w ≠ y := by
          rintro rfl
          exact notin ((unique _ _ _ s yx) ▸ zs)
        exact ⟨w,ns.mem_erase_iff.mpr ⟨wy,(List.mem_cons.mp hw).resolve_left wx⟩,zw,r,s⟩) rfl
      omega

private def partner (Q : Config) (x y : Int) : Prop :=
  ∃ a, Q a ∧ a.1 = x ∧ (a.2.natAbs : Int) = y

private theorem unique_partner (h : BoardN n Q) :
    ∀ x y z, partner Q x y → partner Q x z → y = z := by
  rintro x y z ⟨a,ha,e,rfl⟩ ⟨b,hb,g,rfl⟩
  rw [h.rows _ _ ha hb (e.trans g.symm)]

private theorem row_partner (h : BoardN n Q) (x : Int) (hx : x ∈ positiveRows n) :
    ∃ y ∈ positiveRows n, x ≠ y ∧ partner Q x y ∧ partner Q y x := by
  obtain ⟨pos,axis⟩ := mem_positiveRows.mp hx
  obtain ⟨a,ha,rfl⟩ := h.cover x axis
  have t := h.closed _ ha
  have tt := h.closed _ t
  have ttt := h.closed _ tt
  have neq : a.1 ≠ (a.2.natAbs : Int) := by
    intro e
    have clash : a.1 = (turn a).1 ∨ a.1 = (turn (turn (turn a))).1 := by
      simp only [turn]
      omega
    rcases clash with he|he
    · have bad := h.rows _ _ ha t he
      simp only [turn, Prod.ext_iff] at bad
      omega
    · have bad := h.rows _ _ ha ttt he
      simp only [turn, Prod.ext_iff] at bad
      omega
  have off : a.2 ≠ 0 := by
    intro e
    have bad := h.rows _ _ t ttt (by simp [turn,row,e])
    simp only [turn,Prod.ext_iff] at bad
    omega
  refine ⟨a.2.natAbs,mem_positiveRows.mpr ⟨by omega,?_⟩,neq,⟨a,ha,rfl,rfl⟩,?_⟩
  · obtain ⟨i,hi⟩ := (h.inside _ ha).2
    by_cases ey : 0 < a.2
    · exact ⟨i,by omega⟩
    exact ⟨(n:Int)+1-i,by omega⟩
  · by_cases ey : 0 < a.2
    · exact ⟨_,t,by simp only [turn]; omega⟩
    exact ⟨_,ttt,by simp only [turn]; omega⟩

theorem BoardN.mod_four (h : BoardN n Q) : n % 4 = 0 ∨ n % 4 = 1 := by
  have even := paired_even _ (unique_partner h) _ (nd_positiveRows n) (row_partner h)
  simp only [positiveRows,List.length_map,List.length_range] at even
  omega

theorem off_residues (n : Nat) (off : n % 4 = 2 ∨ n % 4 = 3) : ¬∃ Q, BoardN n Q := by
  rintro ⟨Q,h⟩
  have := h.mod_four
  omega

end QueensGeometry

namespace QueensGrowth
open QueensGeometry

def CountsN (n a : Nat) : Prop :=
  ∃ qs : List Config, qs.Nodup ∧ (∀ Q, Q ∈ qs ↔ BoardN n Q) ∧ qs.length = a

/-- Number of quarter-turn boards, now indexed by the actual board size. -/
def total (n : Nat) : Nat :=
  if n % 4 ≤ 1 then A (n/4) (1 - ((n%4 : Nat):Int)) else 0

theorem countsN_of_size {k n : Nat} {c : Int} (size : (n:Int) = order k c) (a : Nat) :
    CountsN n a ↔ Counts k c a := by
  simp only [CountsN,Counts,boardN_iff size]

theorem countsN_iff (n a : Nat) : CountsN n a ↔ a = total n := by
  unfold total
  split
  · next admissible =>
    have size : (n:Int) = order (n/4) (1 - ((n%4 : Nat):Int)) := by
      unfold order
      omega
    rw [countsN_of_size size]
    apply counts_iff
    omega
  · next off =>
    have none := off_residues n (by omega)
    constructor
    · rintro ⟨qs,_,spec,rfl⟩
      cases qs with
      | nil => rfl
      | cons q qs => exact False.elim (none ⟨q,(spec q).mp List.mem_cons_self⟩)
    · rintro rfl
      exact ⟨[],List.nodup_nil,
        fun Q => ⟨fun h => False.elim (List.not_mem_nil h),fun h => False.elim (none ⟨Q,h⟩)⟩,
        rfl⟩

theorem total_admissible {k n : Nat} {c : Int} (hc : c = 0 ∨ c = 1)
    (size : (n:Int) = order k c) : total n = A k c :=
  (counts_iff hc _).mp ((countsN_of_size size _).mp ((countsN_iff n _).mpr rfl))

theorem total_off (n : Nat) (off : n % 4 = 2 ∨ n % 4 = 3) : total n = 0 := by
  exact if_neg (by omega)

#print axioms countsN_iff

end QueensGrowth
