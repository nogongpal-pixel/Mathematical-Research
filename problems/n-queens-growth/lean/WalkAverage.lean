import WalkTransition

/-! Integrate a pointwise comparison over the partition into prefixes.
The weights may be unequal, paths can stop at different times, and
the estimated next letter need not occur on every path. -/

namespace QueensWalk
open QueensChain

variable {α β : Type}

private theorem keys [DecidableEq β] (xs : List β) :
    ∃ ys : List β, ys.Nodup ∧ ∀ y, y ∈ ys ↔ y ∈ xs := by
  induction xs with
  | nil => exact ⟨[], List.nodup_nil,fun _ => Iff.rfl⟩
  | cons x xs ih =>
    obtain ⟨ys,nd,mem⟩ := ih
    by_cases h : x ∈ ys
    · refine ⟨ys,nd,fun y => ?_⟩
      rw [List.mem_cons,← mem]
      exact ⟨Or.inr,fun t => t.elim (fun eq => eq.symm ▸ h) id⟩
    · exact ⟨x::ys,List.nodup_cons.mpr ⟨h,nd⟩,fun _ => by rw [List.mem_cons,List.mem_cons,mem]⟩

theorem total_eq {xs : List α} {f g : α → Nat} (h : ∀ x ∈ xs, f x = g x) :
    total xs f = total xs g := congrArg List.sum (List.map_congr_left h)

def fibreSum [DecidableEq β] (xs : List α) (key : α → β) (f : α → Nat) (y : β) :=
  total xs (fun x => if key x = y then f x else 0)

theorem grouped [DecidableEq β] (xs : List α) (key : α → β) (f : α → Nat)
    {ys : List β} (nd : ys.Nodup) (mem : ∀ y, y ∈ ys ↔ y ∈ xs.map key) :
    total ys (fibreSum xs key f) = total xs f := by
  unfold fibreSum
  rw [interchange]
  apply total_eq
  intro x hx
  have h := (mem (key x)).mpr (List.mem_map_of_mem hx)
  calc
    _ = total ys (fun y => indicator y (key x) * f x) := by
      apply total_eq
      intro y _
      by_cases eq : key x = y <;> simp [indicator,eq,Ne.symm]
    _ = _ := by rw [total_mul,unique_hit nd h,Nat.one_mul]

theorem total_by_key [DecidableEq β] {xs : List α} (key : α → β)
    {f g : α → Nat} (h : ∀ x ∈ xs, fibreSum xs key f (key x) ≤ fibreSum xs key g (key x)) :
    total xs f ≤ total xs g := by
  obtain ⟨ys,nd,mem⟩ := keys (xs.map key)
  rw [← grouped xs key f nd mem,← grouped xs key g nd mem]
  apply total_le
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ((mem _).mp hy)
  exact h x hx

variable [DecidableEq α] {K i : Nat} {r : Rule α} {L : Law α} {e : α} {a b : Nat}

def acceptedMass (L : Law α) (i : Nat) (ok : List α → Bool) :=
  total L.paths (fun p => if ok (p.take i) then L.weight p else 0)

theorem transition_average (hi : i < K) (ok : List α → Bool)
    (valid : ∀ p ∈ (run K r).paths, ok (p.take i) → e ∈ r.moves (p.take i))
    (lower : ∀ p ∈ (run K r).paths, ok (p.take i) →
      a * total (r.moves (p.take i)) (r.score (p.take i)) ≤ b * r.score (p.take i) e) :
    acceptedMass (run K r) i ok * a ≤ eventMass (run K r).paths (run K r).weight i e * b := by
  let L := run K r
  rw [acceptedMass,eventMass,← total_mul,← total_mul]
  apply total_by_key (List.take i)
  intro p hp
  by_cases h : ok (p.take i) = true
  · have he := valid p hp h
    have pos := Nat.lt_of_lt_of_le (r.positive _ e he) (term_le he (r.score (p.take i)))
    have ratio := transition_rule hp hi e
    rw [if_pos he] at ratio
    calc
      _ = prefixMass L.paths L.weight i p * a := by
        rw [prefixMass,← total_mul]
        apply total_eq
        intro x _
        by_cases eq : x.take i = p.take i <;> simp [eq,h,L]
      _ ≤ transitionMass L i p e * b := by
        apply Nat.le_of_mul_le_mul_right _ pos
        calc
          _ = (a * total (r.moves (p.take i)) (r.score (p.take i))) *
              prefixMass L.paths L.weight i p := by ac_rfl
          _ ≤ (b * r.score (p.take i) e) * prefixMass L.paths L.weight i p :=
            Nat.mul_le_mul_right _ (lower p hp h)
          _ = _ := by unfold L; rw [Nat.mul_assoc, ← ratio]; ac_rfl
      _ = _ := by
        rw [transitionMass,← total_mul]
        apply total_eq
        intro x _
        by_cases eq : x.take i = p.take i <;> by_cases ex : x[i]? = some e <;>
          simp [eq,ex,L,indicator]
  · have zero : ∀ x ∈ L.paths,
        (if x.take i = p.take i then (if ok (x.take i) then L.weight x else 0) * a else 0) = 0 := by
      intro x _
      by_cases eq : x.take i = p.take i <;> simp [eq,h]
    unfold fibreSum
    refine Nat.le_trans (Nat.le_of_eq (total_eq zero)) ?_
    rw [total_const,Nat.mul_zero]
    exact Nat.zero_le _

#print axioms transition_average
end QueensWalk
