import AMGMDefs

/-!
# Arithmetic and geometric means over natural numbers

First prove the integer-mean case. Two entries on opposite sides of
the mean can be replaced by one copy of the mean and one residual
entry, preserving the sum and weakly increasing the product. Remove
the copy of the mean and induct. Multiplying every entry by the list
length makes the mean integral for the final theorem.
-/
namespace QueensAMGM

private theorem above {m : Nat} {xs : List Nat} (h : xs.length*m < xs.sum) :
    ∃ b ∈ xs, m ≤ b := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hx : m ≤ x
    · exact ⟨x,by simp,hx⟩
    rw [List.length_cons,Nat.succ_mul,List.sum_cons] at h
    obtain ⟨b,hb,le⟩ := ih (by omega)
    exact ⟨b,List.mem_cons_of_mem _ hb,le⟩

private theorem below {m : Nat} {xs : List Nat} (h : xs.sum < xs.length*m) :
    ∃ b ∈ xs, b ≤ m := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hx : x ≤ m
    · exact ⟨x,by simp,hx⟩
    rw [List.length_cons,Nat.succ_mul,List.sum_cons] at h
    obtain ⟨b,hb,le⟩ := ih (by omega)
    exact ⟨b,List.mem_cons_of_mem _ hb,le⟩

private theorem balance {a m b : Nat} (ha : a ≤ m) (hb : m ≤ b) :
    ∃ t, a+b = m+t ∧ a*b ≤ m*t := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hb
  refine ⟨a+d, by omega, ?_⟩
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_comm a m]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right d ha) _

/-- Deleting the copy of the mean leaves exactly one fewer factor. -/
private theorem extract_mean {a m : Nat} {xs : List Nat}
    (hs : (a::xs).sum = (a::xs).length*m) :
    ∃ zs : List Nat, zs.length = xs.length ∧ zs.sum = zs.length*m ∧
      prod (a::xs) ≤ m * prod zs := by
  rw [List.length_cons,Nat.succ_mul,List.sum_cons] at hs
  by_cases eq : a = m
  · exact ⟨xs,rfl,by omega,by simp [eq]⟩
  have h : ∃ b ∈ xs, ∃ t, a+b = m+t ∧ a*b ≤ m*t := by
    by_cases ha : a < m
    · obtain ⟨b,hb,le⟩ := above (xs := xs) (m := m) (by omega)
      exact ⟨b,hb,balance (Nat.le_of_lt ha) le⟩
    · obtain ⟨b,hb,le⟩ := below (xs := xs) (m := m) (by omega)
      obtain ⟨t,s,p⟩ := balance le (show m ≤ a by omega)
      exact ⟨b,hb,t,by omega,by rw [Nat.mul_comm a b]; exact p⟩
  obtain ⟨b,hb,t,s,p⟩ := h
  have perm := List.perm_cons_erase hb
  have len := perm.length_eq
  rw [sum_perm perm,List.sum_cons,len] at hs
  refine ⟨t :: xs.erase b, len.symm, ?_, ?_⟩
  · rw [List.sum_cons]
    exact (Nat.add_left_cancel (show m+(t+(xs.erase b).sum) =
      m+(b :: xs.erase b).length*m by omega))
  · rw [prod_cons,prod_perm perm,prod_cons,prod_cons,
      ← Nat.mul_assoc,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ p


theorem amgm_mean (m : Nat) (xs : List Nat) (hs : xs.sum = xs.length*m) :
    prod xs ≤ m^xs.length := by
  suffices ∀ (n : Nat) (ys : List Nat), ys.length = n → ys.sum = ys.length*m →
      prod ys ≤ m^n from this xs.length xs rfl hs
  intro n
  induction n with
  | zero =>
    intro ys h _
    cases ys <;> simp_all
  | succ n ih =>
    intro ys h s
    cases ys with
    | nil => simp at h
    | cons x ys =>
      obtain ⟨zs,lz,sz,le⟩ := extract_mean s
      rw [List.length_cons] at h
      rw [Nat.pow_succ,Nat.mul_comm]
      exact Nat.le_trans le (Nat.mul_le_mul_left m (ih zs (lz.trans (Nat.succ.inj h)) sz))

theorem amgm (xs : List Nat) : prod xs * xs.length ^ xs.length ≤ xs.sum ^ xs.length := by
  have h := amgm_mean xs.sum (xs.map (· * xs.length))
    (by rw [sum_scale,List.length_map,Nat.mul_comm])
  rw [prod_scale,List.length_map] at h
  exact h

#print axioms amgm
end QueensAMGM
