import Scale

/-!
# Discrete Gronwall bound up to the greedy stopping horizon

E is a natural error sequence. F stores upper bounds on its cumulative
drift increments, scaled by the common denominator M. Keeping M on both
sides avoids division at the individual steps. The proof multiplies by
(k−i)^C and uses an elementary Bernoulli inequality to make the weighted
majorant nonincreasing.
-/
namespace QueensTrack
open QueensGrowth (width loss steps step_sum)

variable {E F : Nat → Nat} {M B C k n : Nat}

private theorem bernoulli {d : Nat} (hd : 0 < d) (C : Nat) :
    (d+C)*(d-1)^C ≤ d*d^C := by
  induction C with
  | zero => simp
  | succ C ih =>
    have shift : (d+C+1)*(d-1) ≤ (d+C)*d := by
      calc
        _ = (d+C)*(d-1) + (d-1) := Nat.succ_mul _ _
        _ ≤ (d+C)*(d-1) + (d+C) := Nat.add_le_add_left (by omega) _
        _ = _ := by rw [← Nat.mul_succ,show (d-1).succ = d by omega]
    calc
      _ = ((d+C+1)*(d-1)) * (d-1)^C := by
        rw [Nat.pow_succ,← Nat.add_assoc]
        ac_rfl
      _ ≤ ((d+C)*d)*(d-1)^C := Nat.mul_le_mul_right _ shift
      _ = (d+C)*(d-1)^C*d := Nat.mul_right_comm _ _ _
      _ ≤ d*d^C*d := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [Nat.pow_succ, Nat.mul_assoc]

theorem drift_step {A x d : Nat} (hd : 0 < d) (h : x*d ≤ C*A) :
    (A+x)*(d-1)^C ≤ A*d^C := by
  apply Nat.le_of_mul_le_mul_right _ hd
  have step : (A+x)*d ≤ A*(d+C) := by
    rw [Nat.add_mul,Nat.mul_add,Nat.mul_comm A C]
    exact Nat.add_le_add_left h _
  calc
    _ = ((A+x)*d)*(d-1)^C := Nat.mul_right_comm _ _ _
    _ ≤ A*(d+C)*(d-1)^C := Nat.mul_le_mul_right _ step
    _ = A*((d+C)*(d-1)^C) := Nat.mul_assoc _ _ _
    _ ≤ A*(d*d^C) := Nat.mul_le_mul_left _ (bernoulli hd _)
    _ = _ := by ac_rfl

private theorem append_one (xs : List Nat) (x : Nat) : (xs ++ [x]).sum = xs.sum + x := by
  induction xs with
  | nil => simp
  | cons y ys ih => simp [ih,Nat.add_assoc]

theorem gronwall (hm : 0 < M) (hn : n < k)
    (bound : ∀ j ≤ n, M*E j ≤ M*B + ((List.range j).map F).sum)
    (drift : ∀ i < n, F i * (k-i) ≤ C * (M*E i)) :
    E n * (k-n)^C ≤ B*k^C := by
  let A := fun j => M*B + ((List.range j).map F).sum
  have dec (j : Nat) (hj : j ≤ n) : A j * (k-j)^C ≤ (M*B)*k^C := by
    induction j with
    | zero => simp [A]
    | succ j ih =>
      have h : F j * (k-j) ≤ C * A j :=
        Nat.le_trans (drift j hj) (Nat.mul_le_mul_left _ (bound j (by omega)))
      have step : A (j+1) = A j + F j := by
        simp only [A,List.range_succ,List.map_append,List.map_cons,List.map_nil,append_one,
          Nat.add_assoc]
      rw [step,← Nat.sub_sub]
      exact Nat.le_trans (drift_step (by omega) h) (ih (by omega))
  apply Nat.le_of_mul_le_mul_left _ hm
  rw [← Nat.mul_assoc,← Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (bound n (Nat.le_refl _))) (dec n (Nat.le_refl _))

theorem gronwall_div (hn : n < k)
    (bound : ∀ j ≤ n, E j ≤ B + ((List.range j).map (fun i => C*E i / (k-i))).sum) :
    E n * (k-n)^C ≤ B*k^C := by
  apply gronwall (M := 1) (F := fun i => C*E i / (k-i)) (by decide) hn
  · simpa only [Nat.one_mul] using bound
  · intro i _
    rw [Nat.one_mul]
    exact Nat.div_mul_le_self _ _

/-- Flooring the horizon loses at most a factor two once width² ≤ k. -/
theorem horizon_ratio (hk : width k ^ 2 ≤ k) :
    k ≤ (k-steps k) * (2 * width k ^ 2) := by
  have pos : 0 < width k := by unfold width; omega
  let d := width k ^ 2
  have pd : 0 < d := Nat.pow_pos pos
  have one : 1 ≤ k/d := (Nat.le_div_iff_mul_le pd).mpr (by rw [Nat.one_mul]; exact hk)
  have lower := Nat.mul_le_mul_left d one
  have rem := Nat.mod_lt k pd
  have full := Nat.div_add_mod k d
  have loss_eq : k-steps k = k/d := by
    have h := step_sum k
    rw [show k-steps k = loss k by omega]
    unfold loss d
    rw [Nat.pow_two]
  rw [loss_eq,Nat.mul_comm (k/d)]
  change _ ≤ 2*d*(k/d)
  rw [Nat.mul_assoc]
  omega

theorem gronwall_steps (hm : 0 < M) (hk : width k ^ 2 ≤ k) (hn : n ≤ steps k)
    (bound : ∀ j ≤ n, M*E j ≤ M*B + ((List.range j).map F).sum)
    (drift : ∀ i < n, F i * (k-i) ≤ C * (M*E i)) :
    E n ≤ B * (2 * width k ^ 2)^C := by
  have hk0 : 0 < k := Nat.lt_of_lt_of_le (Nat.pow_pos (by unfold width; omega)) hk
  have ratio : k ≤ (k-n)*(2*width k ^ 2) :=
    Nat.le_trans (horizon_ratio hk) (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left hn _))
  have pos := Nat.pos_of_mul_pos_right (Nat.lt_of_lt_of_le hk0 ratio)
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := C) pos)
  refine Nat.le_trans (gronwall hm (by omega) bound drift) ?_
  rw [Nat.mul_assoc, Nat.mul_comm _ ((k-n)^C), ← Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ratio _)

#print axioms gronwall_steps
end QueensTrack
