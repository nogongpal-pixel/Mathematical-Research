import Walk
import MarginalLower

/-!
# Weighted stopped matching process

At each stage of the greedy construction the monitor may halt the
process. Otherwise the choices are all canonical edges disjoint from
the history, scored by the current time and the edge. Exhausting the
choices also stops the process. This defines the law without any
estimates on the probabilities of success or failure.
-/
namespace QueensWalk
open QueensGeometry QueensOrient QueensCompletion QueensPerm QueensChain
open QueensGrowth (steps Successful width target MarginalEstimate)

def boardMoves (k : Nat) (c : Int) (stop : List Cell → Bool) (p : List Cell) : List Cell :=
  if stop p then [] else
    (edges k).filter (fun e => p.all (fun x => decide (Apart c x e)))

def PositiveScore (k : Nat) (q : Nat → Cell → Nat) : Prop :=
  ∀ i, ∀ e ∈ edges k, 0 < q i e

variable {k m i : Nat} {c : Int} {p : List Cell} {e : Cell} {stop : List Cell → Bool}
  {q a b : Nat → Cell → Nat} {hq : PositiveScore k q}

theorem mem_boardMoves :
    e ∈ boardMoves k c stop p ↔ stop p = false ∧ e ∈ edges k ∧ ∀ x ∈ p, Apart c x e := by
  cases h : stop p <;> simp [boardMoves,h,List.all_eq_true]

def boardRule (k : Nat) (c : Int) (q : Nat → Cell → Nat) (stop : List Cell → Bool)
    (hq : PositiveScore k q) : Rule Cell where
  moves := boardMoves k c stop
  score p := q p.length
  nd p := by
    unfold boardMoves
    split
    · exact List.nodup_nil
    exact (nd_edges k).filter _
  positive _ e he := hq _ e (mem_boardMoves.mp he).2.1

def boardLaw (k : Nat) (c : Int) (q : Nat → Cell → Nat) (stop : List Cell → Bool)
    (hq : PositiveScore k q) : Law Cell :=
  run (steps k) (boardRule k c q stop hq)

theorem board_spec (k : Nat) (c : Int) (q : Nat → Cell → Nat) (stop : List Cell → Bool)
    (hq : PositiveScore k q) :
    Spec (steps k) (boardRule k c q stop hq) (boardLaw k c q stop hq) :=
  run_spec _ _

theorem board_step (hp : p ∈ (boardLaw k c q stop hq).paths) (he : p[i]? = some e) :
    stop (p.take i) = false ∧ e ∈ edges k ∧ ∀ x ∈ p.take i, Apart c x e :=
  mem_boardMoves.mp ((board_spec k c q stop hq).step p hp i e he)

theorem board_edges (hp : p ∈ (boardLaw k c q stop hq).paths) :
    ∀ e ∈ p, e ∈ edges k := by
  intro e he
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp he
  exact (board_step hp (List.getElem?_eq_getElem hj)).2.1

theorem board_pack (hp : p ∈ (boardLaw k c q stop hq).paths) : Pack k c p := by
  refine ⟨fun _ he => (mem_edges.mp (board_edges hp _ he)).1,
    List.pairwise_iff_getElem.mpr ?_⟩
  intro i j hi hj lt
  have mem : p[i] ∈ p.take j :=
    List.mem_iff_getElem.mpr ⟨i,by rw [List.length_take]; omega, List.getElem_take⟩
  exact (board_step hp (List.getElem?_eq_getElem hj)).2.2 _ mem

theorem board_oriented (hp : p ∈ (boardLaw k c q stop hq).paths) :
    ∀ e ∈ p, e.1 < e.2 := fun _ he => (mem_edges.mp (board_edges hp _ he)).2

theorem board_nd (hp : p ∈ (boardLaw k c q stop hq).paths) : p.Nodup :=
  pack_unique (board_pack hp)

/-- The walk itself is executable. Classical logic is used only to name
the success filter for the existential absorber predicate. -/
noncomputable def keep (k : Nat) (c : Int) (p : List Cell) : Bool := by
  classical
  exact decide (p.length = steps k ∧ Rich k c p)

theorem keep_iff : keep k c p = true ↔ p.length = steps k ∧ Rich k c p := by
  simp [keep]

theorem board_success (hp : p ∈ (boardLaw k c q stop hq).paths) (h : keep k c p) :
    Successful k c p :=
  ⟨(keep_iff.mp h).1, board_pack hp, (keep_iff.mp h).2, board_oriented hp⟩

theorem board_failure (hp : p ∈ (boardLaw k c q stop hq).paths) :
    (!keep k c p) = true ↔ p.length < steps k ∨ ¬Rich k c p := by
  have len := (board_spec k c q stop hq).len p hp
  have h : (!keep k c p) = true ↔ ¬ (keep k c p = true) := by cases keep k c p <;> decide
  rw [h,keep_iff]
  by_cases r : Rich k c p <;> simp [r] <;> omega

/-- Only analytic estimates on the explicit law remain as inputs. -/
structure BoardEstimate (k : Nat) (c : Int) (m : Nat) (q : Nat → Cell → Nat)
    (stop : List Cell → Bool) (hq : PositiveScore k q) (a b : Nat → Cell → Nat) : Prop where
  den : ∀ i < k, ∀ e ∈ grid k, 0 < b i e
  bound : ∀ p ∈ (boardLaw k c q stop hq).paths, ∀ i < steps k, ∀ e, p[i]? = some e →
    a i e * q i e ≤ b i e * total (boardMoves k c stop (p.take i)) (q i)
  rare : let L := boardLaw k c q stop hq
         total (L.paths.filter (fun p => !keep k c p)) L.weight * (width k * width k) ≤ L.mass
  event : let L := boardLaw k c q stop hq
          (target k c m * fact (steps k) ^ (8*m)) ^ L.mass *
            eventProduct L.paths L.weight k (grid k) b ^ (8*m) ≤
          (2^(k/2) * (2^k)^(8*m)) ^ L.mass *
            eventProduct L.paths L.weight k (grid k) a ^ (8*m)

theorem marginal_of_board (h : BoardEstimate k c m q stop hq a b) :
    MarginalEstimate k c m := by
  let L := boardLaw k c q stop hq
  have spec := board_spec k c q stop hq
  have inv : InverseBound L.paths L.weight (steps k) a b := by
    apply spec.inverse
    intro p hp i hi e he
    have lt := (List.getElem?_eq_some_iff.mp he).choose
    change a i e * q (p.take i).length e ≤
      b i e * total (boardMoves k c stop (p.take i)) (q (p.take i).length)
    rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt lt)]
    exact h.bound p hp i hi e he
  refine ⟨L.paths,keep k c,L.weight,a,b,spec.nd,fun p hp =>
    ⟨spec.len p hp,(board_pack hp).bounds⟩,fun _ hp => board_success hp,
    spec.pos,h.den,?_,spec.mass,h.rare,h.event⟩
  intro i _ p hp e he
  exact inv i (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp he).choose
    (spec.len p hp)) p hp e he

#print axioms board_pack
#print axioms marginal_of_board
end QueensWalk
