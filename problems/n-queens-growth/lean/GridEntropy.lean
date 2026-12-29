import GridMass
import GridRate

/-!
# A uniform elementary upper bound for the ordinary grid entropy

On the cells, the ratio of support size to total normalized mass is at
most n. On each slack family this ratio is at most two for cutoff n
and at most three for cutoff n−1 when the total slack is positive.
The product estimate below includes zero weights and zero total slack.
-/
namespace QueensGrid
open QueensGeometry QueensAMGM QueensPerm
open QueensGrowth (moment)

private def trim (w : List Nat) := w.filter (fun a => decide (0 < a))

private theorem trim_preserves (w : List Nat) :
    (trim w).sum = w.sum ∧ moment (trim w) = moment w := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons a w ih =>
    cases a with
    | zero =>
      have h : trim (0::w) = trim w := by simp [trim]
      rw [h]
      simpa [moment] using ih
    | succ a =>
      have h : trim ((a+1)::w) = (a+1) :: trim w := by simp [trim]
      rw [h,List.sum_cons,List.sum_cons,ih.1]
      exact ⟨rfl,congrArg ((a+1)^(a+1) * ·) ih.2⟩

private theorem moment_pos (w : List Nat) : 0 < moment w := by
  rw [← (trim_preserves w).2]
  exact QueensGrowth.moment_pos _ (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)

private theorem support_bound (w : List Nat) {m D a : Nat} (sum : w.sum = m*D)
    (len : w.length ≤ m*a) : D^(m*D) ≤ moment w * a^(m*D) := by
  have sub : (trim w).length ≤ m*a := Nat.le_trans (List.length_filter_le _ _) len
  have bound := QueensGrowth.entropy_bound (w := trim w)
    (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
  rw [(trim_preserves w).1, (trim_preserves w).2, sum] at bound
  have pos : 0 < m^(m*D) := by
    cases m with
    | zero => simp
    | succ m => exact Nat.pow_pos (Nat.succ_pos _)
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ = (m*D)^(m*D) := (Nat.mul_pow _ _ _).symm
    _ ≤ (trim w).length^(m*D) * moment w := bound
    _ ≤ (m*a)^(m*D) * moment w := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left sub _)
    _ = _ := by rw [Nat.mul_pow]; ac_rfl

variable {n t D : Nat} {X : Matrix}

theorem matrix_size (ok : Admissible n D X) : X.length ≤ n*n := by
  let square := (coordinates n).flatMap fun i => (coordinates n).map fun j => (i,j)
  have len : (coordinates n).length = n := by simp [coordinates]
  have sq : square.length = n*n := by
    unfold square
    rw [flat_length _ (n := n) (fun _ _ => by rw [List.length_map,len]),len]
  have sub : ∀ p ∈ X.map Prod.fst, p ∈ square := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    obtain ⟨a,b⟩ := ok.inside q hq
    exact List.mem_flatMap.mpr ⟨q.1.1,coord_mem.mpr a,
      List.mem_map.mpr ⟨q.1.2,coord_mem.mpr b,rfl⟩⟩
  have h := QueensOrient.size_bound ok.nodup sub
  rwa [List.length_map,sq] at h

private theorem line_bound (hn : 0 < n) (ok : Admissible n D X)
    (lo : n-1 ≤ t) (hi : t ≤ n) {f : Cell → Int} (hf : f=plusLine ∨ f=diag) :
    D^((2*t+1-n)*D) ≤ lineMoment t D X f * 4^(n*D) := by
  let w := slackList t D X f
  have h : w.sum = (2*t+1-n)*D := line_mass ok lo hf
  have len : w.length = 2*t+1 := by unfold w slackList; rw [List.length_map,signed_length]
  change _ ≤ moment w * _
  by_cases z : 2*t+1-n = 0
  · rw [z,Nat.zero_mul,Nat.pow_zero]
    exact Nat.mul_pos (moment_pos w) (Nat.pow_pos (by decide))
  by_cases e : t=n
  · refine Nat.le_trans (support_bound w (a := 2) h (by omega)) (Nat.mul_le_mul_left _ ?_)
    rw [show (4:Nat) = 2^2 by rfl,← Nat.pow_mul,← Nat.mul_assoc]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))
  refine Nat.le_trans (support_bound w (a := 4) h (by omega)) (Nat.mul_le_mul_left _ ?_)
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))

theorem entropy_bound (hn : 0 < n) (_hD : 0 < D) (ok : Admissible n D X)
    (lo : n-1 ≤ t) (hi : t ≤ n) :
    massPower n t D ≤ gridMoment t D X * ((16*n)^n)^D := by
  have cells : D^(n*D) ≤ cellMoment X * n^(n*D) :=
    support_bound _ (cell_mass ok) (by rw [List.length_map]; exact matrix_size ok)
  have both := Nat.mul_le_mul (line_bound hn ok lo hi (.inl rfl))
    (line_bound hn ok lo hi (.inr rfl))
  unfold massPower gridMoment slackMoment
  rw [show 4*t+2-n = n+((2*t+1-n)+(2*t+1-n)) by omega,Nat.add_mul,Nat.add_mul,
      Nat.pow_add,Nat.pow_add]
  apply Nat.le_trans (Nat.mul_le_mul cells both)
  rw [← Nat.pow_mul (16*n),Nat.mul_pow 16,show 16 = 4*4 by rfl,Nat.mul_pow 4]
  exact Nat.le_of_eq (by ac_rfl)

#print axioms entropy_bound
end QueensGrid
