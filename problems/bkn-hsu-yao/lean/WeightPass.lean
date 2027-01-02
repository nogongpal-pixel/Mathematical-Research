/-
Model ID: GPT-6 (exact ID unavailable)
Two sweeps for the strict inequalities and the tied level on a ray.
There are n levels, indexed from 0, and n+1 gaps indexed by the
number of bottom levels discarded. The weak side has m levels.
-/
import ExponentTower
namespace BKN.WeightPass
open BKN.ExponentTower

structure Level where
  op : Ops
  tower : op.Filtration
  exactLayer : tower.Exact
  unitOp : op.F
  gamma : op.F
  unitPass : op.Pass unitOp
  gammaPass : op.Pass gamma
  regular : op.F → Prop
  zero : regular op.zero
  add : ∀ f g, regular f → regular g → regular (op.plus f g)

namespace Level
variable (l : Level)

def Solved := ∀ f, l.op.Pass f → l.regular f

def Terms (i : Nat) := ∀ x, l.regular ((l.tower.layer i).lift x)

theorem solve (stable : l.tower.Stable)
    (terms : ∀ j, j < l.tower.length → l.Terms j) : l.Solved :=
  l.tower.transfer l.exactLayer stable l.regular l.zero l.add terms

end Level

structure Ray where
  n : Nat
  m : Nat
  count : m ≤ n
  level : Nat → Level
  gap : Nat → Prop
  total : gap 0
  empty : gap n
  left : ∀ i, i < n → (level i).regular (level i).gamma → gap i
  right : ∀ i, i < n → (level i).regular (level i).unitOp → gap (i+1)

namespace Ray
variable (r : Ray)

def Solved := (∀ k, k ≤ r.n → r.gap k) ∧ (∀ i, i < r.n → (r.level i).Solved)

def Adjacent (i : Nat) :=
  (i < r.m ∧ r.gap i) ∨ (r.m ≤ i ∧ r.gap (i+1))

/-- The only term that may depend on an adjacent gap is the one for
the identity projection. All positive sizes have to be supplied freely. -/
structure Ready : Prop where
  stable : ∀ i, i < r.n → (r.level i).tower.Stable
  extreme : ∀ i, i < r.n → ∀ j, j < (r.level i).tower.length →
    (j = 0 → r.Adjacent i) → (r.level i).Terms j

theorem atLevel (h : r.Ready) (i : Nat) (hi : i < r.n) (g : r.Adjacent i) :
    (r.level i).Solved :=
  (r.level i).solve (h.stable i hi) (fun j hj => h.extreme i hi j hj (fun _ => g))

private theorem fromBelow (h : r.Ready) :
    ∀ k, k ≤ r.m → r.gap k
  | 0, _ => r.total
  | i+1, hi =>
    let le := Nat.le_trans hi r.count
    let g := fromBelow h i (Nat.le_of_succ_le hi)
    r.right i le (r.atLevel h i le (.inl ⟨hi,g⟩) _ (r.level i).unitPass)

private theorem fromAbove (h : r.Ready) :
    ∀ k i, i+k = r.n → r.m ≤ i → r.gap i
  | 0, i, e, _ => (show r.n = i from e.symm) ▸ r.empty
  | k+1, i, e, p =>
    let le := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right i k)) (Nat.le_of_eq e)
    let g := fromAbove h k (i+1) ((Nat.succ_add i k).trans e) (Nat.le.step p)
    r.left i le (r.atLevel h i le (.inr ⟨p,g⟩) _ (r.level i).gammaPass)

private theorem upper (h : r.Ready) (i : Nat) (p : r.m ≤ i) (e : i ≤ r.n) : r.gap i :=
  let ⟨k,hk⟩ := Nat.le.dest e
  r.fromAbove h k i hk p

theorem sweep (h : r.Ready) : r.Solved :=
  ⟨fun k hk =>
    match Nat.lt_or_ge k r.m with
    | .inl lt => r.fromBelow h k (Nat.le_of_lt lt)
    | .inr ge => r.upper h k ge hk,
   fun i hi => r.atLevel h i hi
    (match Nat.lt_or_ge i r.m with
      | .inl lt => .inl ⟨lt,r.fromBelow h i (Nat.le_of_lt lt)⟩
      | .inr ge => .inr ⟨ge,r.upper h (i+1) (Nat.le.step ge) hi⟩)⟩

/-- Reading a strict selection at a limiting ray uses either a gap or
a projected admissible operator on the tied level. The implication is
the restriction of the operator to the indicated summand. -/
def Reads (P : Prop) : Prop :=
  (∃ i, i ≤ r.n ∧ (r.gap i → P)) ∨
  (∃ i, i < r.n ∧ ∃ f, (r.level i).op.Pass f ∧ ((r.level i).regular f → P))

theorem read {P : Prop} (h : r.Solved) (w : r.Reads P) : P :=
  match w with
  | .inl ⟨i,hi,hp⟩ => hp (h.1 i hi)
  | .inr ⟨i,hi,f,hf,hp⟩ => hp (h.2 i hi f hf)

end Ray

/-- Each family fixes the datum, support, grading point and a single
weight of the ambient split center. 'Dir' ranges over strict selections
including the direction. 'Vertex' is a ray of a closed sign chamber.
Priority numbers count the distinct better ray values. -/
structure Family where
  Dir : Type
  Vertex : Type
  ok : Dir → Prop
  bound : Dir → Nat
  priority : Vertex → Nat
  ray : Vertex → Ray

namespace Family
variable (a : Family)

/-- One can separate equal-size components of the product algebra and
list them consecutively, since the different extreme projections are
orthogonal on the stratum. Each term then needs just one refinement.
The geometry and passage through smaller inducing groups enter here. -/
structure Inputs : Prop where
  close : ∀ p, a.ok p ∨ ∃ x, a.priority x ≤ a.bound p ∧ (a.ray x).Reads (a.ok p)
  stable : ∀ x i, i < (a.ray x).n → ((a.ray x).level i).tower.Stable
  refine : ∀ x i, i < (a.ray x).n → ∀ j, j < ((a.ray x).level i).tower.length →
    (j = 0 ∧ ((a.ray x).Adjacent i → ((a.ray x).level i).Terms j)) ∨
    ∃ p, a.bound p < a.priority x ∧ (a.ok p → ((a.ray x).level i).Terms j)

def Cleared := ∀ p, a.ok p

theorem allRays (e : a.Inputs) : ∀ x, (a.ray x).Solved :=
  let go : ∀ k x, a.priority x = k → (a.ray x).Solved :=
    fun k => Nat.strongRecOn
      (motive := fun k => ∀ x, a.priority x = k → (a.ray x).Solved) k
      (fun _ ih x hx =>
        let prior : ∀ p, a.bound p < a.priority x → a.ok p :=
          fun p hp => match e.close p with
          | .inl h => h
          | .inr ⟨y,hy,c⟩ =>
            let lt := Nat.lt_of_le_of_lt hy hp
            (a.ray y).read (ih _ (Nat.lt_of_lt_of_le lt (Nat.le_of_eq hx)) y rfl) c
        (a.ray x).sweep ⟨e.stable x,fun i hi j hj h =>
          match e.refine x i hi j hj with
          | .inl ⟨z,hz⟩ => hz (h z)
          | .inr ⟨p,hp,u⟩ => u (prior p hp)⟩)
  fun x => go _ x rfl

theorem allCuts (e : a.Inputs) : a.Cleared :=
  fun p => match e.close p with
    | .inl h => h
    | .inr ⟨x,_,r⟩ => (a.ray x).read (a.allRays e x) r

end Family

/-- 'prepare' uses only strict selections from strictly smaller ranks.
No mixed assertion on the group currently being treated is used. -/
structure System where
  D : Type
  rank : D → Nat
  family : D → Family
  prepare : ∀ d, (∀ d', rank d' < rank d → (family d').Cleared) → (family d).Inputs

namespace System
variable (s : System)

theorem allRanks : ∀ d, (s.family d).Cleared :=
  let go : ∀ k d, s.rank d = k → (s.family d).Cleared :=
    fun k => Nat.strongRecOn
      (motive := fun k => ∀ d, s.rank d = k → (s.family d).Cleared) k
      (fun _ ih d hd => (s.family d).allCuts (s.prepare d
        (fun d' lt => ih _ (Nat.lt_of_lt_of_le lt (Nat.le_of_eq hd)) d' rfl)))
  fun d => go _ d rfl

end System
end BKN.WeightPass
#print axioms BKN.WeightPass.Ray.sweep
#print axioms BKN.WeightPass.Family.allRays
#print axioms BKN.WeightPass.System.allRanks
