import GridBand
import GreedyMarginal

/-! Jensen's inequality for entropy with integer weights. The cases
of vanishing entries and zero total mass are included. -/
namespace QueensGrid
open QueensChain QueensUpper QueensAMGM QueensMass
open QueensGrowth (moment)

theorem entropy_with_zeros (w : List Nat) :
    w.sum^w.sum ≤ w.length^w.sum * moment w := by
  have trim (xs : List Nat) : ∃ u : List Nat, u.length ≤ xs.length ∧ u.sum = xs.sum ∧
      moment u = moment xs ∧ ∀ x ∈ u, 0 < x := by
    induction xs with
    | nil => exact ⟨[],Nat.le_refl _,rfl,rfl,by simp⟩
    | cons x xs ih =>
      obtain ⟨u,le,h,eq,pos⟩ := ih
      cases x with
      | zero =>
        exact ⟨u,Nat.le_trans le (Nat.le_succ _),by simpa using h,
          by simpa [moment] using eq,pos⟩
      | succ x =>
        exact ⟨(x+1)::u,Nat.succ_le_succ le,by simp [h],
          congrArg ((x+1)^(x+1) * ·) eq,List.forall_mem_cons.mpr ⟨Nat.succ_pos _,pos⟩⟩
  obtain ⟨u,le,h,eq,pos⟩ := trim w
  have t := QueensGrowth.entropy_bound u pos
  rw [h,eq] at t
  exact Nat.le_trans t (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left le _))

theorem repeated (n x : Nat) :
    (List.replicate n x).sum = n*x ∧ moment (List.replicate n x) = (x^x)^n := by
  induction n with
  | zero => simp [moment]
  | succ n ih =>
    rw [List.replicate_succ,List.sum_cons,ih.1,Nat.succ_mul,Nat.pow_succ]
    exact ⟨Nat.add_comm _ _,(congrArg (x^x * ·) ih.2).trans (Nat.mul_comm _ _)⟩

theorem blend (a b x y : Nat) :
    (a*x+b*y)^(a*x+b*y) ≤ (a+b)^(a*x+b*y) * ((x^x)^a * (y^y)^b) := by
  have h := entropy_with_zeros (List.replicate a x ++ List.replicate b y)
  have split (l t : List Nat) : moment (l++t) = moment l * moment t := by
    rw [moment,List.map_append,prod_append]; rfl
  rw [sum_append,List.length_append,List.length_replicate,List.length_replicate,
    split,(repeated a x).1,(repeated b y).1,(repeated a x).2,(repeated b y).2] at h
  exact h

theorem interpolate {m : Nat} (x y : Nat) :
    mult (List.range m) (fun a => ((m-a)*x+a*y)^((m-a)*x+a*y)) ≤
      m ^ total (List.range m) (fun a => (m-a)*x+a*y) *
      ((x^x) ^ total (List.range m) (fun a => m-a) *
      (y^y) ^ total (List.range m) (fun a => a)) := by
  rw [← mult_power,← mult_power,← mult_power,← mult_mul,← mult_mul]
  apply mult_mono
  intro a ha
  have t := blend (m-a) a x y
  rwa [Nat.sub_add_cancel (Nat.le_of_lt (List.mem_range.mp ha))] at t

#print axioms interpolate
end QueensGrid
