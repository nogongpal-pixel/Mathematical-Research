import Geometry
import Embedding
import Matching

/-! The actual placement count, with uniqueness of the count witnessed by a
duplicate-free enumeration of predicates on cells. Here c=1 means 4k,
and c=0 means 4k+1. -/
namespace QueensGrowth
open QueensGeometry QueensOrient

def shape (c : Int) (ps : List Edge) : Config :=
  place c (fun p => p ∈ ps)

def boards (k : Nat) (c : Int) : List Config :=
  (placements k c).map (shape c)

def A (k : Nat) (c : Int) := (boards k c).length
def B (k : Nat) (c : Int) := (pairings k c).length

def Counts (k : Nat) (c : Int) (a : Nat) : Prop :=
  ∃ qs : List Config, qs.Nodup ∧ (∀ Q, Q ∈ qs ↔ Board k c Q) ∧ qs.length = a

variable {c : Int} {k : Nat}

theorem board_spec (hc : c = 0 ∨ c = 1) (Q : Config) :
    Q ∈ boards k c ↔ Board k c Q := by
  rw [boards, List.mem_map]
  constructor
  · rintro ⟨ps,hps,rfl⟩
    exact place_board hc (matched hps)
  · intro h
    obtain ⟨ps,hps,hs⟩ := exists_repr (select_matching hc h)
    have eq : (fun p => p ∈ ps) = select c Q := funext fun p => propext (hs p)
    exact ⟨ps,hps, (congrArg (place c) eq).trans (place_select hc h)⟩

theorem boards_nodup (k : Nat) (hc : c = 0 ∨ c = 1) :
    (boards k c).Nodup := by
  apply List.pairwise_map.mpr
  apply (nd_placements k c).imp_of_mem
  intro p q hp hq ne he
  have he' := congrArg (select c) he
  unfold shape at he'
  rw [select_place hc (matched hp), select_place hc (matched hq)] at he'
  exact ne (repr_unique hp hq (fun a => iff_of_eq (congrFun he' a)))

theorem counts_iff (hc : c = 0 ∨ c = 1) (a : Nat) :
    Counts k c a ↔ a = A k c := by
  constructor
  · rintro ⟨qs,nd,spec,rfl⟩
    classical
    exact Nat.le_antisymm
      (QueensCompletion.nodup_bound nd (fun p hp => (board_spec hc p).mpr ((spec p).mp hp)))
      (QueensCompletion.nodup_bound (boards_nodup k hc)
        (fun p hp => (spec p).mpr ((board_spec hc p).mp hp)))
  · rintro rfl
    exact ⟨boards k c, boards_nodup k hc, board_spec hc, rfl⟩

theorem factor (k : Nat) (c : Int) : A k c = 2^k * B k c := by
  simp only [A, boards, List.length_map, B, count_factor]

theorem exact_scaled (k : Nat) (c : Int) : A k c / 2^k = B k c := by
  rw [factor, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]

theorem positive (hc : c = 0 ∨ c = 1) (hk : 4 ≤ k) : 0 < B k c :=
  of_realized hc (Queens.universal_matching k hk)

theorem board_sandwich (hc : c = 0 ∨ c = 1) (hk : 4 ≤ k) {a : Nat} (ha : Counts k c a) :
    2^k ≤ a ∧ a = 2^k * B k c ∧ a ≤ 2^k * oddProduct k ∧ a ≤ (4*k)^k := by
  rw [(counts_iff hc _).mp ha]
  have upper : A k c ≤ (4*k)^k := by
    rw [A, boards, List.length_map]
    exact raw_upper _ _
  refine ⟨?_, factor k c, ?_, upper⟩
  · rw [factor]
    exact Nat.le_mul_of_pos_right _ (positive hc hk)
  · rw [factor]
    exact Nat.mul_le_mul_left _ (pairing_bound _ _)

#check board_sandwich
#print axioms board_sandwich
#print axioms exact_scaled
end QueensGrowth
