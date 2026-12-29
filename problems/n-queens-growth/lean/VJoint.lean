import VCodegree
import VFacts

/-!
# One-step union and intersection estimates

Fix a vertex of the observed edge. A loss occurs if the sampled edge
misses this vertex but meets at least one of the other three. The gap
between the sum of their hit weights and the loss weight is bounded by
the sum over the six unordered pairs of vertices.
-/
namespace QueensV
open QueensGeometry QueensOrient QueensChain

variable {k L R Z : Nat} {c : Int} {S : List Cell} {q : Cell → Nat}
  {x e : Cell} {v a b d : V}

theorem blocked_count (hc : c=0 ∨ c=1) (nd : S.Nodup) (legal : ∀ x ∈ S, x ∈ edges k)
    (hx : x ∈ edges k) (free : v ∉ verts c x) :
    (S.filter (fun e => decide (v ∈ verts c e ∧ ¬Apart c x e))).length ≤ 12 := by
  have len : ((verts c x).flatMap (catalogue c v)).length ≤ 12 := by
    generalize h : verts c x = us
    have all (ys : List V) : (ys.flatMap (catalogue c v)).length ≤ ys.length*3 := by
      induction ys with
      | nil => simp
      | cons u ys ih =>
        have bound := catalogue_bound c v u
        rw [List.flatMap_cons,List.length_append,List.length_cons]
        omega
    have l := all us
    have ll : us.length = 4 := by rw [← h,verts_length]
    rw [ll] at l
    exact l
  refine Nat.le_trans (size_bound (nd.filter _) ?_) len
  intro y hy
  obtain ⟨hy,h⟩ := List.mem_filter.mp hy
  obtain ⟨mem,clash⟩ := of_decide_eq_true h
  apply Classical.byContradiction
  intro absent
  apply clash
  rw [apart_iff hx (legal _ hy)]
  intro u hu hv
  have ne : v ≠ u := fun eq => free (eq.symm ▸ hu)
  exact absent (List.mem_flatMap.mpr ⟨u,hu,catalogue_mem hc (legal _ hy)
    ne (onEdge_of_mem mem) (onEdge_of_mem hv)⟩)

private theorem triple {xs : List V} (len : xs.length = 3) :
    ∃ a b d, xs = [a,b,d] := by
  obtain ⟨a,ys,rfl⟩ := List.exists_cons_of_length_pos (show 0 < xs.length by omega)
  rw [List.length_cons] at len
  obtain ⟨b,zs,rfl⟩ := List.exists_cons_of_length_pos (show 0 < ys.length by omega)
  rw [List.length_cons] at len
  obtain ⟨d,ws,rfl⟩ := List.exists_cons_of_length_pos (show 0 < zs.length by omega)
  rw [List.length_cons] at len
  have e : ws = [] := List.length_eq_zero_iff.mp (by omega)
  exact ⟨a,b,d,by rw [e]⟩

private theorem four (hx : x ∈ edges k) (he : e ∈ edges k)
    (perm : (verts c e).Perm [v,a,b,d]) :
    Apart c x e ↔ v ∉ verts c x ∧ a ∉ verts c x ∧ b ∉ verts c x ∧ d ∉ verts c x := by
  rw [apart_iff hx he]
  constructor
  · exact fun h => ⟨fun hv => h _ hv (perm.mem_iff.mpr (by simp)),
      fun ha => h _ ha (perm.mem_iff.mpr (by simp)),
      fun hb => h _ hb (perm.mem_iff.mpr (by simp)),fun hd => h _ hd (perm.mem_iff.mpr (by simp))⟩
  · rintro ⟨hv,ha,hb,hd⟩ u hu hit
    have mem := perm.mem_iff.mp hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl <;> contradiction

private theorem inclusion (V A B D Q : Prop) [Decidable V] [Decidable A]
    [Decidable B] [Decidable D] [Decidable Q] (w : Nat)
    (no : Q ↔ ¬ V ∧ ¬ A ∧ ¬ B ∧ ¬ D) :
    (if Q then 0 else w) ≤
        (if V then w else 0) + (if A then w else 0) + (if B then w else 0) + (if D then w else 0) ∧
    (if V then 0 else if Q then 0 else w) ≤
        (if A then w else 0) + (if B then w else 0) + (if D then w else 0) ∧
    (if A then w else 0) + (if B then w else 0) + (if D then w else 0) ≤
        (if V then 0 else if Q then 0 else w) +
        (if V ∧ A then w else 0) + (if V ∧ B then w else 0) + (if V ∧ D then w else 0) +
        (if A ∧ B then w else 0) + (if A ∧ D then w else 0) + (if B ∧ D then w else 0) := by
  by_cases hv : V <;> by_cases ha : A <;> by_cases hb : B <;> by_cases hd : D <;>
    simp [no,hv,ha,hb,hd] <;> omega

private theorem collect (legal : ∀ x ∈ S, x ∈ edges k) (he : e ∈ edges k)
    (perm : (verts c e).Perm [v,a,b,d]) (q : Cell → Nat) :
    let h := hits c S q
    let p := both c S q
    clashes c S q e ≤ h v + h a + h b + h d ∧
    losses c S q e v ≤ h a + h b + h d ∧
    h a + h b + h d ≤ losses c S q e v + p v a + p v b + p v d + p a b + p a d + p b d := by
  have point := fun x hx =>
    inclusion _ _ _ _ _ (q x) (four (legal x hx) he perm)
  simp only [hits,both,clashes,losses,← total_add]
  exact ⟨total_le fun x hx => (point x hx).1,
    total_le fun x hx => (point x hx).2.1,total_le fun x hx => (point x hx).2.2⟩

theorem move_to_front {xs : List V} (h : v ∈ xs) : xs.Perm (v :: xs.erase v) := by
  induction xs with
  | nil => contradiction
  | cons u xs ih =>
    by_cases eq : u=v
    · subst u
      rw [List.erase_cons_head]
    rw [List.erase_cons_tail (by simpa using eq)]
    exact (List.Perm.cons u (ih ((List.mem_cons.mp h).resolve_left (Ne.symm eq)))).trans
      (List.Perm.swap _ _ _)

theorem joint_bounds (hc : c=0 ∨ c=1) (nd : S.Nodup) (legal : ∀ x ∈ S, x ∈ edges k)
    (he : e ∈ edges k) (hv : v ∈ verts c e) (small : ∀ x ∈ S, q x * R^2 ≤ 2*L*Z)
    (vertex : ∀ u ∈ verts c e, hits c S q u * R ≤ 3*Z) :
    clashes c S q e * R ≤ 12*Z ∧
    losses c S q e v ≤ total ((verts c e).erase v) (hits c S q) ∧
    total ((verts c e).erase v) (hits c S q) * R^2 ≤ losses c S q e v * R^2 + 36*L*Z := by
  have len : ((verts c e).erase v).length = 3 := by rw [List.length_erase_of_mem hv,verts_length]
  obtain ⟨a,b,d,eq⟩ := triple len
  have perm : (verts c e).Perm (v :: (verts c e).erase v) := move_to_front hv
  rw [eq] at perm
  obtain ⟨upper,lower,correction⟩ := collect legal he perm q
  rw [eq,total_cons,total_cons,total_cons,total_nil,Nat.add_zero,← Nat.add_assoc]
  refine ⟨?_,lower,?_⟩
  · have av := vertex v hv
    have aa := vertex a (perm.mem_iff.mpr (by simp))
    have ab := vertex b (perm.mem_iff.mpr (by simp))
    have ad := vertex d (perm.mem_iff.mpr (by simp))
    have bound := Nat.mul_le_mul_right R upper
    simp only [Nat.add_mul] at bound
    omega
  · have distinct := perm.nodup (verts_nd hc he)
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at distinct
    have va := joint_weight hc nd legal small distinct.1.1
    have vb := joint_weight hc nd legal small distinct.1.2.1
    have vd := joint_weight hc nd legal small distinct.1.2.2
    have ab := joint_weight hc nd legal small distinct.2.1.1
    have ad := joint_weight hc nd legal small distinct.2.1.2
    have bd := joint_weight hc nd legal small distinct.2.2.1
    have bound := Nat.mul_le_mul_right (R^2) correction
    simp only [Nat.add_mul] at bound ⊢
    rw [Nat.mul_assoc 6] at va vb vd ab ad bd
    rw [Nat.mul_assoc 36]
    omega

#print axioms joint_bounds
#print axioms blocked_count
end QueensV
