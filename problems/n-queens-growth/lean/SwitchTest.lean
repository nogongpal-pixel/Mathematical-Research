import SwitchCover

/-! A computable candidate count and a local drift check using only
the current prefix, the scores and the legal next edges. -/
namespace QueensSwitch
open QueensGeometry QueensOrient QueensCompletion QueensAzuma QueensGrowth QueensWalk

private def diagD (p : Cell) := ((p.1 - p.2).natAbs : Int)
private def diagS (c : Int) (p : Cell) := p.1 + p.2 - c

private def finiteCandidate (c : Int) (p : List Cell) (a b : Int) (t : Cell) : Prop :=
  (∃ e ∈ p, Orients t e) ∧
  (¬Label c (b,t.2) (diagD (a,t.1)) ∧ ¬Label c (b,t.2) (diagS c (a,t.1))) ∧
  Unused c p (diagD (a,t.1)) ∧ Unused c p (diagS c (a,t.1)) ∧
  Unused c p (diagD (b,t.2)) ∧ Unused c p (diagS c (b,t.2))

private instance (c : Int) (p : List Cell) (a b : Int) (t : Cell) :
    Decidable (finiteCandidate c p a b t) := by
  unfold finiteCandidate
  infer_instance

private theorem finite_iff (c : Int) (p : List Cell) (a b : Int) (t : Cell) :
    finiteCandidate c p a b t ↔ Candidate c p a b t := by
  constructor
  · rintro ⟨sel,⟨l,r⟩,u,v,x,y⟩
    refine ⟨sel,?_,?_⟩
    · rintro _ (rfl|rfl)
      · exact l
      exact r
    rintro _ ((rfl|rfl)|(rfl|rfl))
    · exact u
    · exact v
    · exact x
    exact y
  · intro h
    exact ⟨h.selected,⟨h.separated _ (.inl rfl),h.separated _ (.inr rfl)⟩,
      h.fresh _ (.inl (.inl rfl)),h.fresh _ (.inl (.inr rfl)),
      h.fresh _ (.inr (.inl rfl)),h.fresh _ (.inr (.inr rfl))⟩

def tally (k : Nat) (c : Int) (a : Cell) (p : List Cell) : Int :=
  ((grid k).filter (fun t => decide (finiteCandidate c p a.1 a.2 t))).length

theorem tally_eq (k : Nat) (c : Int) (a : Cell) (p : List Cell) :
    tally k c a p = ((switches k c a p).length : Int) := by
  unfold tally switches
  congr 3
  funext t
  exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq,finite_iff])

def moves (k : Nat) (c : Int) (p : List Cell) := boardMoves k c (fun _ => false) p

def scoreChange (k : Nat) (c : Int) (q : Nat → Cell → Nat) (a : Cell) (p : List Cell) :=
  isum (moves k c p) (fun e => (q p.length e:Int) * (tally k c a (p ++ [e]) - tally k c a p))

def Local (k : Nat) (c : Int) (q : Nat → Cell → Nat) (plan : Plan k) (p : List Cell) : Prop :=
  let Z := QueensChain.total (moves k c p) (q p.length)
  ∀ a ∈ grid k, a.1 ≠ a.2 → Free p a.1 → Free p a.2 →
    (reward plan.early plan.gain p.length:Int) * Z ≤
      (k:Int) * scoreChange k c q a p + (plan.C:Int) * tally k c a p * Z

instance (k : Nat) (c : Int) (q : Nat → Cell → Nat) (plan : Plan k) (p : List Cell) :
    Decidable (Local k c q plan p) := by
  unfold Local
  dsimp only
  infer_instance

def checkLocal (k : Nat) (c : Int) (q : Nat → Cell → Nat) (plan : Plan k) (p : List Cell) :=
  decide (Local k c q plan p)

theorem checkLocal_iff (k : Nat) (c : Int) (q : Nat → Cell → Nat) (plan : Plan k) (p : List Cell) :
    checkLocal k c q plan p ↔ Local k c q plan p :=
  decide_eq_true_iff

end QueensSwitch
