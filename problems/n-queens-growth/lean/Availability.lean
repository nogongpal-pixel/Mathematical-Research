import Exposure
import Exceptional

/-! Nonexceptional candidate edges have a different member of the
padded matching blocking each vertex. Hence the exact exposure
inequality holds with exponent 4 for real edges, and 2 for dummy edges. -/
namespace QueensPadding
open QueensGeometry QueensOrient QueensExposure QueensPerm

def arity : AugEdge → Nat
  | .inl _ => 4
  | .inr _ => 2

def vertices (c : Int) : AugEdge → List Vertex
  | .inl p => [.inl p.1, .inl p.2, .inr (.inl (p.1-p.2).natAbs),
    .inr (.inl (p.1+p.2-c))]
  | .inr p => [.inr (.inl p.2), .inr (.inr p.1)]

def free (c : Int) (e q : AugEdge) : Bool :=
  (vertices c e).all (fun v => (vertices c q).all (fun u => decide (v ≠ u)))

variable {k i : Nat} {c : Int} {e q : AugEdge} {M : List AugEdge}

theorem vertices_length (c : Int) (e : AugEdge) : (vertices c e).length = arity e := by
  cases e <;> rfl

theorem mem_vertices {v : Vertex} : v ∈ vertices c e ↔ Touches c e v := by
  cases e <;> rcases v with a|(d|j) <;>
    simp [vertices, Touches, primaries, labels, dummies, two]

theorem free_iff : free c e q = true ↔ ∀ v, Touches c e v → ¬ Touches c q v := by
  simp only [free, List.all_eq_true, decide_eq_true_eq, mem_vertices]
  constructor
  · intro h v he hq
    exact h v he v hq rfl
  · intro h v he u hq eq
    exact h v he (eq.symm ▸ hq)

theorem vertices_nd (hc : c=0 ∨ c=1) (he : Allowed k e) : (vertices c e).Nodup := by
  cases e with
  | inl p =>
    obtain ⟨hv,lt⟩ := mem_edges.mp he
    unfold Valid at hv
    simp [vertices]
    omega
  | inr p => simp [vertices]

theorem covered (hc : c=0 ∨ c=1) (hm : Perfect k c M) (he : Allowed k e)
    {v : Vertex} (hv : Touches c e v) : ∃ q ∈ M, Touches c q v := by
  rcases v with a|(d|j)
  · apply List.mem_flatMap.mp (hm.prim.mem_iff.mpr ?_)
    apply mem_indices.mpr
    cases e with
    | inl p =>
      have h := (mem_edges.mp he).1
      unfold Valid at h
      simp [Touches,primaries] at hv
      omega
    | inr p => simp [Touches,primaries] at hv
  · apply List.mem_flatMap.mp (hm.diag.mem_iff.mpr ?_)
    cases e with
    | inl p =>
      have h := (mem_edges.mp he).1
      unfold Valid at h
      simp [Touches,labels,two] at hv
      apply mem_indices.mpr
      omega
    | inr p =>
      simp [Touches,labels] at hv
      subst d
      exact he.2
  · apply List.mem_flatMap.mp (hm.aux.mem_iff.mpr ?_)
    cases e with
    | inl p => simp [Touches,dummies] at hv
    | inr p =>
      simp [Touches,dummies] at hv
      subst j
      exact he.1

private theorem distinct_reps (hne : ¬ Exceptional c M e) {vs : List Vertex}
    (nd : vs.Nodup) (h : ∀ v ∈ vs, Touches c e v ∧ ∃ q ∈ M, Touches c q v) :
    ∃ bs : List AugEdge, bs.Nodup ∧ bs.length = vs.length ∧
      ∀ q ∈ bs, q ∈ M ∧ ∃ v ∈ vs, Touches c q v := by
  induction vs with
  | nil => exact ⟨[],by simp⟩
  | cons v vs ih =>
    obtain ⟨fresh,nd'⟩ := List.nodup_cons.mp nd
    obtain ⟨ve,q,qm,vq⟩ := h v List.mem_cons_self
    have tail := fun u hu => h u (List.mem_cons_of_mem v (l := vs) hu)
    obtain ⟨bs,bnd,bl,rep⟩ := ih nd' tail
    refine ⟨q :: bs, List.nodup_cons.mpr ⟨?_,bnd⟩, by simp [bl], ?_⟩
    · intro hq
      obtain ⟨_,u,hu,uq⟩ := rep q hq
      exact hne ⟨q,qm,v,u,fun eq => fresh (eq.symm ▸ hu),ve,(tail u hu).1,vq,uq⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|hb
      · exact ⟨qm,v,List.mem_cons_self,vq⟩
      obtain ⟨am,u,hu,ua⟩ := rep a hb
      exact ⟨am,u,List.mem_cons_of_mem v hu,ua⟩

theorem blockers (hc : c=0 ∨ c=1) (nd : M.Nodup) (hm : Perfect k c M) (he : Allowed k e)
    (hne : ¬ Exceptional c M e) : (M.filter (free c e)).length + arity e ≤ M.length := by
  obtain ⟨bs,bnd,bl,rep⟩ := distinct_reps hne (vertices_nd hc he)
    (fun _ hv => ⟨mem_vertices.mp hv,covered hc hm he (mem_vertices.mp hv)⟩)
  rw [← vertices_length c e, ← bl, ← List.length_append]
  refine size_bound (List.pairwise_append.mpr ⟨?_,bnd,?_⟩) ?_
  · exact nd.filter _
  · intro a ha b hb eq
    subst b
    obtain ⟨_,v,hv,va⟩ := rep a hb
    exact free_iff.mp (List.mem_filter.mp ha).2 v (mem_vertices.mp hv) va
  · intro a ha
    rcases List.mem_append.mp ha with hf|hb
    · exact (List.mem_filter.mp hf).1
    exact (rep a hb).1

theorem available_bound (hc : c=0 ∨ c=1) (hm : M ∈ padded k c)
    (he : Allowed k e) (hne : ¬ Exceptional c M e) (hi : i ≤ 3*k) :
    (avoiding (free c e) i M).length * (3*k) ^ arity e ≤ fact (3*k) * (3*k-i) ^ arity e := by
  obtain ⟨nd,hl⟩ := padded_properties hc hm
  rw [← hl]
  exact exposure_bound nd (by omega) (blockers hc nd (padded_perfect hc hm) he hne)

#print axioms available_bound
end QueensPadding
