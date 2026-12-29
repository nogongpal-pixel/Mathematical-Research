import VertexControl
import KernelSurvival

/-! One-step survival follows from four upper bounds on weighted
incidence at a free candidate's vertices. Counting a move more than
once in the union only weakens the lower survival estimate. -/
namespace QueensGreedy
open QueensGeometry QueensOrient QueensWalk QueensChain
open QueensGrowth (steps loss)

variable {k i G H E : Nat} {c : Int} {f : Density k} {e : Cell} {p : List Cell}
  {δ ε : Nat → Nat}

def primaryScore (S : List Cell) (w : Cell → Nat) (j : Int) :=
  total S (fun x => if Primary x j then w x else 0)

def labelScore (c : Int) (S : List Cell) (w : Cell → Nat) (d : Int) :=
  total S (fun x => if Label c x d then w x else 0)

def vertexCheck (f : Density k) (c : Int) (i M ε : Nat) (S : List Cell) (e : Cell) :=
  let w := score f c i
  FourHits M ε (total S w) (k-i)
    (residual f c i (first e)) (residual f c i (second c e))
    (load f c (first e)) (load f c (second c e))
    (primaryScore S w e.1) (primaryScore S w e.2)
    (labelScore c S w (first e)) (labelScore c S w (second c e))

instance (f : Density k) (c : Int) (i M ε : Nat) (S : List Cell) (e : Cell) :
    Decidable (vertexCheck f c i M ε S e) := by
  unfold vertexCheck FourHits HitBound
  infer_instance

theorem vertex_cover (c : Int) (S : List Cell) (w : Cell → Nat) (he : e.1 < e.2) :
    total S w ≤ total (S.filter (fun x => decide (Apart c x e))) w +
      (primaryScore S w e.1 + primaryScore S w e.2 +
        labelScore c S w (first e) + labelScore c S w (second c e)) := by
  unfold primaryScore labelScore
  rw [QueensPadding.total_filter,← total_add,← total_add,← total_add,← total_add]
  apply total_le
  intro x _
  by_cases h : Apart c x e
  · rw [if_pos (decide_eq_true h)]
    exact Nat.le_add_right _ _
  have clash : Primary x e.1 ∨ Primary x e.2 ∨ Label c x (first e) ∨ Label c x (second c e) := by
    by_cases g : Primary x e.1 ∨ Primary x e.2 ∨ Label c x (first e) ∨ Label c x (second c e)
    · exact g
    exfalso
    apply h
    constructor
    · intro j hx hj
      rcases hj with rfl|rfl
      · exact g (.inl hx)
      exact g (.inr (.inl hx))
    · intro d hx hd
      have eq : d = first e ∨ d = second c e := by
        unfold Label at hd
        unfold first second
        omega
      rcases eq with rfl|rfl
      · exact g (.inr (.inr (.inl hx)))
      exact g (.inr (.inr (.inr hx)))
  rcases clash with h₁|h₂|h₃|h₄
  · rw [if_pos h₁]; omega
  · rw [if_pos h₂]; omega
  · rw [if_pos h₃]; omega
  · rw [if_pos h₄]; omega

theorem load_step (hs : Strict f c) (hi : i < steps k) (d : Int) :
    (k-i)*load f c d ≤ residual f c i d ∧
    residual f c (i+1) d = residual f c i d - load f c d := by
  have lt := Nat.lt_of_lt_of_le hi (show steps k ≤ k from Nat.sub_le _ _)
  have bd : (i+1)*load f c d < k*f.D :=
    Nat.mul_lt_mul_of_le_of_lt lt (hs d) (by omega)
  have h := Nat.mul_le_mul_left k (Nat.le_of_lt (hs d))
  rw [residual_exact f c hs lt, residual, Nat.sub_mul]
  rw [Nat.succ_mul] at bd ⊢
  omega

structure VertexBounds (f : Density k) (c : Int) (G H : Nat) (δ ε : Nat → Nat) : Prop where
  strict : Strict f c
  cross : ∀ i < steps k,
    6*(law f c).mass + 4*ε i*(k-i)^2 ≤ δ i*(k-i)^2
  hits : ∀ i < steps k, ∀ e ∈ edges k, ∀ p ∈ (law f c).paths,
    ready f c G H i (p.take i) = true → freeAt c e (p.take i) = true →
    vertexCheck f c i (law f c).mass (ε i) (boardMoves k c (stop f c) (p.take i)) e

theorem hazard_of_vertices (h : VertexBounds f c G H δ ε) : Hazard f c G H δ := by
  intro i hi e he p hp good op
  have lt := Nat.lt_of_lt_of_le hi (show steps k ≤ k from Nat.sub_le _ _)
  obtain ⟨h₁,e₁⟩ := load_step h.strict hi (first e)
  obtain ⟨h₂,e₂⟩ := load_step h.strict hi (second c e)
  have hits := h.hits i hi e he p hp good op
  have cover := vertex_cover c (boardMoves k c (stop f c) (p.take i))
    (score f c i) (mem_edges.mp he).2
  rw [P,den,e₁,e₂,← Nat.sub_sub]
  exact four_control (show 0 < k-i by omega) h₁ h₂ cover hits (h.cross i hi)

theorem survival_of_vertices (h : VertexBounds f c G H δ ε) (pos : 0 < G)
    (budget : steps k * total (edges k) f.w * E ≤ loss k * (law f c).mass * (k*f.D))
    (tolerance : ∀ i < steps k, ∀ e ∈ edges k,
      G * ((law f c).mass-E) * P f c i e +
        H * coefficient f * (accumulated f c G H δ i + badMass f c G H i) ≤
      H * ((law f c).mass * P f c i e)) :
    SurvivalBound f c G H E δ :=
  ⟨pos,budget,hazard_of_vertices h,tolerance⟩

#print axioms hazard_of_vertices
end QueensGreedy
