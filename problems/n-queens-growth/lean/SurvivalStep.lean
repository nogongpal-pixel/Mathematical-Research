import KernelAvailability

/-! A one-step comparison at each prefix. The event that an edge
remains free includes all real moves incompatible with none of its
vertices. Sum their exact conditional masses. This lower bound works
also when a stopped history is continued by a null. -/
namespace QueensGreedy
open QueensGeometry QueensOrient QueensWalk QueensChain
open QueensGrowth (steps loss)

variable {α β : Type}

theorem fibre_add [DecidableEq β] (xs : List α) (key : α → β) (f g : α → Nat) (y : β) :
    fibreSum xs key (fun x => f x + g x) y =
    fibreSum xs key f y + fibreSum xs key g y := by
  unfold fibreSum
  rw [← total_add]
  apply total_eq
  intro x _
  split <;> simp

theorem fibre_mul [DecidableEq β] (xs : List α) (key : α → β) (f : α → Nat)
    (a : Nat) (y : β) :
    fibreSum xs key (fun x => f x * a) y = fibreSum xs key f y * a := by
  unfold fibreSum
  rw [← total_mul]
  apply total_eq
  intro x _
  split <;> simp

def portion [DecidableEq α] (L : Law α) (i : Nat) (ok : List α → Bool) (p : List α) :=
  if ok (p.take i) then L.weight p else 0

theorem fibre_portion [DecidableEq α] (L : Law α) (i : Nat) (ok : List α → Bool) (p : List α) :
    fibreSum L.paths (List.take i) (portion L i ok) (p.take i) =
    if ok (p.take i) then prefixMass L.paths L.weight i p else 0 := by
  by_cases h : ok (p.take i) = true
  · rw [if_pos h]
    apply total_eq
    intro x _
    by_cases eq : x.take i = p.take i <;> simp [portion,eq,h]
  · rw [if_neg h]
    refine Nat.eq_zero_of_le_zero (Nat.le_trans
      (total_le (g := fun _ => 0) ?_) (by rw [total_const,Nat.mul_zero]; exact Nat.le_refl _))
    intro x _
    by_cases eq : x.take i = p.take i <;> simp [portion,eq,h]

def freeAt (c : Int) (e : Cell) (p : List Cell) : Bool :=
  p.all (fun x => decide (Apart c x e))

def survive (f : Density k) (c : Int) (i : Nat) (e : Cell) :=
  acceptedMass (law f c) i (freeAt c e)

def badMass (f : Density k) (c : Int) (G H i : Nat) :=
  acceptedMass (law f c) i (fun p => !ready f c G H i p)

def safeMoves (f : Density k) (c : Int) (e : Cell) (p : List Cell) :=
  (boardMoves k c (stop f c) p).filter (fun x => decide (Apart c x e))

def safeScore (f : Density k) (c : Int) (i : Nat) (e : Cell) (p : List Cell) :=
  total (safeMoves f c e p) (score f c i)

variable {k i G H : Nat} {c : Int} {f : Density k} {e : Cell} {p : List Cell}

private theorem sum_transitions (L : Law Cell) {S : List Cell} (nd : S.Nodup)
    (op : freeAt c e (p.take i) = true) (safe : ∀ x ∈ S, Apart c x e) :
    total S (transitionMass L i p) ≤
    fibreSum L.paths (List.take i) (portion L (i+1) (freeAt c e)) (p.take i) := by
  unfold transitionMass
  rw [interchange]
  apply total_le
  intro y _
  by_cases eq : y.take i = p.take i
  · cases sy : y[i]? with
    | none => simp [total_const]
    | some x =>
      by_cases hx : x ∈ S
      · have hnext : freeAt c e (y.take (i+1)) = true := by
          rw [List.take_succ,eq,sy]
          simp [freeAt, safe x hx] at op ⊢
          exact op
        have a : total S (fun z => if y.take i = p.take i ∧ some x = some z then L.weight y else 0) =
            total S (fun z => indicator z x * L.weight y) := by
          apply total_eq
          intro z _
          by_cases h : z = x <;> simp [indicator,h,eq,Ne.symm]
        rw [a,total_mul,unique_hit nd hx,Nat.one_mul]
        simp [portion,eq,hnext]
      · refine Nat.le_trans (total_le (g := fun _ => 0) ?_) ?_
        · intro z hz
          have ne : x ≠ z := fun h => hx (h.symm ▸ hz)
          simp [ne]
        · simp [total_const]
  · simp [eq,total_const]

theorem safe_weight (hp : p ∈ (law f c).paths) (hi : i < steps k)
    (op : freeAt c e (p.take i) = true) (len : (p.take i).length = i) :
    let L := law f c
    safeScore f c i e (p.take i) * prefixMass L.paths L.weight i p ≤
    normal f c i (p.take i) *
      fibreSum L.paths (List.take i) (portion L (i+1) (freeAt c e)) (p.take i) := by
  let L := law f c
  let r := boardRule k c (score f c) (stop f c) (score_pos f c)
  let S := safeMoves f c e (p.take i)
  have nd : S.Nodup := (r.nd (p.take i)).filter _
  have safe : ∀ x ∈ S, Apart c x e := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left _ (sum_transitions L nd op safe))
  unfold safeScore
  rw [Nat.mul_comm (normal _ _ _ _),← total_mul,← total_mul]
  apply total_le
  intro x hx
  have he : x ∈ r.moves (p.take i) := (List.mem_filter.mp hx).1
  have h := transition_rule (r:=r) hp hi x
  rw [if_pos he] at h
  change total (boardMoves k c (stop f c) (p.take i)) (score f c (p.take i).length) *
    transitionMass L i p x = score f c (p.take i).length x * prefixMass L.paths L.weight i p at h
  rw [len,Nat.mul_comm _ (transitionMass _ _ _ _)] at h
  exact Nat.le_of_eq h.symm

end QueensGreedy
