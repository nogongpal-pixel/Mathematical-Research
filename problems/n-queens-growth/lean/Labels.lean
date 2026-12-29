import Std

/-!
Local label facts for quarter-turn symmetric queens on a board of order 4k+r.
Here c = 1-r. The primary indices are 1,...,2k. The auxiliary indices are
positive diagonal labels in 1,...,4k. The final two results bound the number
of candidate partners or oriented switches affected by one prescribed label.
Only the local combinatorics is formalized in this file.
-/

namespace QueensLabels

abbrev Valid (k i j : Int) : Prop :=
  1 ≤ i ∧ i < j ∧ j ≤ 2*k

/-- The two labels of an ordered pair i < j. -/
abbrev Uses (c i j d : Int) : Prop :=
  d = j-i ∨ d = i+j-c

/-- A label of an edge with fixed primary endpoint a and variable endpoint x.
No order on a and x is imposed. -/
abbrev Incident (c a x d : Int) : Prop :=
  d = x-a ∨ d = a-x ∨ d = a+x-c

variable {k c i j u v d e a x : Int}

/-- The labels are strictly ordered, so an unordered label set has a canonical order. -/
theorem label_bounds (hc : c = 0 ∨ c = 1) (h : Valid k i j) :
    1 ≤ j-i ∧ j-i < i+j-c ∧ i+j-c ≤ 4*k := by
  unfold Valid at h
  omega

/-- Two distinct shared labels force the same pair of primary indices. -/
theorem labels_determine_edge (hc : c = 0 ∨ c = 1)
    (h : Valid k i j) (g : Valid k u v) (ne : d ≠ e)
    (hd : Uses c i j d) (he : Uses c i j e)
    (gd : Uses c u v d) (ge : Uses c u v e) :
    i = u ∧ j = v := by
  have h₁ := label_bounds hc h
  have h₂ := label_bounds hc g
  unfold Uses at *
  omega

theorem incident_iff (h : i < j) (positive : 0 < d) :
    Uses c i j d ↔ Incident c i j d ∧ Incident c j i d := by
  unfold Uses Incident
  omega

theorem other_endpoint (h : Incident c a x d) :
    x = a+d ∨ x = a-d ∨ x = d+c-a := by
  unfold Incident at h
  omega

/-- The last two candidates sum to c ≤ 1. At most one can be a positive integer. -/
def partners (c a d : Int) : List Int :=
  [a+d, max (a-d) (d+c-a)]

theorem endpoint_mem (hc : c = 0 ∨ c = 1) (hx : 1 ≤ x)
    (h : Incident c a x d) : x ∈ partners c a d := by
  have hp := other_endpoint h
  simp only [partners, List.mem_cons, List.not_mem_nil, or_false]
  omega

/-- A duplicate-free subcollection cannot outnumber its list of candidates. -/
private theorem list_bound {xs ys : List Int} (nd : xs.Nodup)
    (sub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,nd'⟩ := List.nodup_cons.mp nd
    have hx := sub x (by simp)
    have tail : ∀ y ∈ xs, y ∈ ys.erase x := by
      intro y hy
      have ne : y ≠ x := by
        intro eq
        exact fresh (eq ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (sub y (List.mem_cons_of_mem x hy))
    have le := ih nd' tail
    have pos : 0 < ys.length := List.length_pos_of_mem hx
    rw [List.length_erase_of_mem hx] at le
    rw [List.length_cons]
    omega

/-- A primary index and an auxiliary label occur together in at most two edges. -/
theorem at_most_two (hc : c = 0 ∨ c = 1) (a d : Int) (xs : List Int)
    (nd : xs.Nodup) (hits : ∀ x ∈ xs, 1 ≤ x ∧ Incident c a x d) :
    xs.length ≤ 2 :=
  list_bound (ys := partners c a d) nd fun x hx =>
    endpoint_mem hc (hits x hx).1 (hits x hx).2

/-- A switch replaces an oriented pair (x,y) with (a,x) and (b,y). Among
oriented candidates with no repeat on either side, a fixed label d can
block at most four candidates. The list consists of affected candidates only. -/
theorem at_most_four_switches (hc : c = 0 ∨ c = 1) (a b d : Int)
    (ps : List (Int × Int)) (left : (ps.map Prod.fst).Nodup)
    (right : (ps.map Prod.snd).Nodup)
    (hits : ∀ p ∈ ps, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
      (Incident c a p.1 d ∨ Incident c b p.2 d)) :
    ps.length ≤ 4 := by
  let mark : Int × Int → Int := fun p =>
    if p.1 ∈ partners c a d then 2*p.1 else 2*p.2+1
  have nd : (ps.map mark).Nodup := by
    apply List.pairwise_map.mpr
    have hl := List.pairwise_map.mp left
    have hr := List.pairwise_map.mp right
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    have l := List.pairwise_iff_getElem.mp hl i j hi hj hij
    have r := List.pairwise_iff_getElem.mp hr i j hi hj hij
    unfold mark
    split <;> split <;> omega
  let candidates := (partners c a d).map (fun z => 2*z) ++
    (partners c b d).map (fun z => 2*z+1)
  have sub : ∀ n ∈ ps.map mark, n ∈ candidates := by
    intro n hn
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hn
    obtain ⟨hx,hy,hit⟩ := hits p hp
    apply List.mem_append.mpr
    unfold mark
    split
    · rename_i loc
      exact Or.inl (List.mem_map.mpr ⟨p.1,loc,rfl⟩)
    · rename_i miss
      have second := hit.resolve_left fun h => miss (endpoint_mem hc hx h)
      exact Or.inr (List.mem_map.mpr ⟨p.2,endpoint_mem hc hy second,rfl⟩)
  have bound := list_bound nd sub
  rw [List.length_map] at bound
  exact bound

#print axioms label_bounds
#print axioms labels_determine_edge
#print axioms incident_iff
#print axioms other_endpoint
#print axioms endpoint_mem
#print axioms at_most_two
#print axioms at_most_four_switches

end QueensLabels
