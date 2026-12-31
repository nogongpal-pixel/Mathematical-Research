module

public import MirrorPeriods.TrianglesExtra.Rows

/-!
# Periodicity of the actual polynomial counts on a fixed side and sharpness
-/

@[expose] public section
noncomputable section
open Multiset
namespace MirrorPeriods.Triangles.ZM

variable {n m u v : V} {f g h : LP} {a b k l x y : ℕ} {L R : Multiset ℕ} {c p : ℤ}
variable {A B D : Tags}

theorem occurs_extend (s : Sides a b) (hab : a ≤ b) (z : Pairs a b) :
    Occurs (extend s.left hab z) ↔ Occurs z := by
  exact alpha s z.val.1.parts_sum z.val.2.parts_sum z.property.second

def extendActual (s : Sides a b) (hab : a ≤ b) (z : Actual a b) : Actual a (b+a) :=
  ⟨extend s.left hab z.val,(occurs_extend s hab _).mpr z.property⟩

theorem extendActual_inj (s : Sides a b) (hab : a ≤ b) :
    Function.Injective (extendActual s hab) := by
  intro x y he
  exact Subtype.ext (extend_injective s.left hab (congrArg Subtype.val he))

theorem actual_step (s : Sides a b) (hb : 2*a ≤ b) (hc : a*(a-1) ≤ b) :
    Z a (b+a) = Z a b ∧ Zstar a (b+a) = Zstar a b := by
  have ha := s.left
  have h : a ≤ b := by omega
  let e := Equiv.ofBijective _ (extend_bijective ha hb hc)
  let g := Equiv.ofBijective _ (extendFull_bijective ha hb hc)
  rw [card_Z s.add (by omega),card_Z s (by omega),card_Zstar s.add (by omega),card_Zstar s (by omega)]
  constructor
  · symm
    apply Nat.card_congr
    exact Equiv.subtypeEquiv e fun z => (occurs_extend s h z).symm
  symm
  apply Nat.card_congr
  exact Equiv.subtypeEquiv g fun z => (occurs_extend s h z.val).symm

theorem actual_shift (s : Sides a b) (hb : max (2*a) (a*(a-1)) ≤ b) (k : ℕ) :
    Z a (b+a*k) = Z a b ∧ Zstar a (b+a*k) = Zstar a b := by
  induction k
  · simp
  case succ k ih =>
    have st : Sides a (b+a*k) := ⟨s.left,Nat.add_pos_left s.right _,by
      rw [add_comm b,mul_comm a,Nat.coprime_mul_right_add_right]
      exact s.coprime⟩
    obtain ⟨hx,hy⟩ := actual_step st (by omega) (by omega)
    rw [Nat.mul_succ,← add_assoc]
    exact ⟨hx.trans ih.1,hy.trans ih.2⟩

theorem actual_side (s : Sides a b) (s' : Sides a k) (hb : max (2*a) (a*(a-1)) ≤ b)
    (hk : max (2*a) (a*(a-1)) ≤ k) (he : b%a = k%a) :
    Z a b = Z a k ∧ Zstar a b = Zstar a k := by
  have ht : b + a*(k/a) = k + a*(b/a) := by
    have := Nat.mod_add_div b a
    have := Nat.mod_add_div k a
    omega
  have h := actual_shift s hb (k/a)
  rw [ht,(actual_shift s' hk _).1,(actual_shift s' hk _).2] at h
  exact ⟨h.1.symm,h.2.symm⟩

theorem adj_sides (ha : 0 < a) : Sides a (a+1) := by
  exact ⟨ha,Nat.succ_pos _,Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)⟩

theorem familyD (ha : 0 < a) : Realized a (a+1) {a} (replicate (a+1) 1) := by
  apply (vertical_single (adj_sides ha) (sides_one (Nat.succ_pos _)).symm (by simp [add_comm]) rfl).mpr
  exact column_one (Nat.succ_pos _)

theorem familyD_flip (s : Sides a b) (ha : 2 ≤ a) (he : a+1+b = a*(a+1)) :
    Realized a b {a} (replicate (a+1) (a-1)) := by
  have hr : largest (replicate (a+1) 1) < a :=
    lt_of_le_of_lt (largest_le.mpr (fun _ h => (mem_replicate.mp h).2.le)) (by omega)
  have hf := (beta (adj_sides s.left) s (sum_singleton _) (R := replicate (a+1) 1) (by simp [add_comm])
    (fun _ h => by rw [(mem_replicate.mp h).2]; decide) hr.le (by rwa [card_replicate])).mp (familyD s.left)
  rwa [flips_map hr,map_replicate] at hf

theorem actual_side_sharp (ha : 3 ≤ a) (hb : b+1 = a*(a-1)) :
    a.Coprime b ∧ Z a b < Z a (b+a) := by
  classical
  have ha' : 1 ≤ a := by omega
  have ht : a < b := by nlinarith [Nat.sub_add_cancel ha']
  have s : Sides a b := ⟨ha',by omega,(side_sharp ha hb).1⟩
  refine ⟨s.coprime,?_⟩
  rw [card_Z s ht.ne,card_Z s.add (by omega),Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_injective_not_surjective _ (extendActual_inj s ht.le)
  intro hs
  have he : b+a = (a+1)*(a-1) := by nlinarith [Nat.sub_add_cancel ha']
  let p := onePart a s.left
  let q := rectangle (show 0 < a-1 by omega) he
  have hr : Realized a (b+a) p.parts q.parts := familyD_flip s.add (by omega) (by nlinarith [Nat.sub_add_cancel ha'])
  obtain ⟨z,hz⟩ := hs ⟨⟨(p,q),hr.admissible s.add (by omega)⟩,hr⟩
  have hi := (Pairs.project (congrArg Subtype.val hz)).2
  change a ::ₘ z.val.val.2.parts = replicate (a+1) (a-1) at hi
  have hh := (mem_replicate.mp (hi ▸ mem_cons_self a z.val.val.2.parts : a ∈ replicate (a+1) (a-1))).2
  omega

end MirrorPeriods.Triangles.ZM
