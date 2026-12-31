module

public import MirrorPeriods.IndexExtra.Weights

/-!
# Indexed equations along the loop
-/

@[expose] public section
namespace MirrorPeriods.Index

variable {a : List ℤ} {d x : ℤ} {i n : ℕ}

/-- The weight at position i, or the endpoint if the path is exhausted. -/
def slot (a : List ℤ) (d x : ℤ) (i : ℕ) : ℤ := endpoint (a.take i) d x

/-- Cyclic successor, including the arrow from the final variable to the first. -/
def arrowTarget {r : ℕ} (i : Fin r) : Fin r :=
  if hi : i.val+1 < r then ⟨i.val+1,hi⟩ else ⟨0, i.pos⟩

theorem slot_zero (a : List ℤ) (d x : ℤ) : slot a d x 0 = x := rfl

theorem slot_end (a : List ℤ) (d x : ℤ) : slot a d x a.length = endpoint a d x := by
  simp [slot]

theorem slot_succ (d x : ℤ) (hi : i < a.length) :
    slot a d x (i+1) = d-a[i]*slot a d x i := by
  simp only [slot, List.take_succ_eq_append_getElem hi, endpoint_append, endpoint]

theorem slot_cons (b : ℤ) (a : List ℤ) (d x : ℤ) (i : ℕ) :
    slot (b::a) d x (i+1) = slot a d (d-b*x) i := by
  simp [slot,endpoint]

theorem slot_ofFn (a : List ℤ) (d x : ℤ) :
    List.ofFn (fun i : Fin a.length => slot a d x i.val) = weightsWalk a d x := by
  induction a generalizing x with
  | nil => simp [weightsWalk]
  | cons b a ih =>
    rw [List.length_cons, List.ofFn_succ, weightsWalk]
    simp only [Fin.val_zero, slot_zero, Fin.val_succ, slot_cons, ih]

theorem slot_sum (a : List ℤ) (d x : ℤ) :
    ∑ i : Fin a.length, slot a d x i.val = (weightsWalk a d x).sum := by
  rw [← List.sum_ofFn, slot_ofFn]

abbrev Position (n : ℕ) := Fin (loop n).length

def firstSlot (n : ℕ) : Position n := ⟨0, by rw [loop_length]; omega⟩

def finalSlot (n : ℕ) : Position n :=
  ⟨(loop n).length-1, Nat.sub_lt (by rw [loop_length]; omega) (by decide)⟩

def beta (i : Position n) := (loop n)[i.val]

def weightAt (i : Position n) := slot (loop n) (loopDegree n) (loopDegree n-vPrime n) i.val

def powerAt (i : Position n) := slot (loop n) 0 1 i.val

theorem beta_large (i : Position n) : 2 ≤ beta i := loop_exponents n _ (List.getElem_mem _)

theorem loop_sign (n : ℕ) : (-1:ℤ)^(loop n).length = -1 := by
  rw [loop_length, pow_add, pow_mul]
  simp

theorem power_endpoint (n : ℕ) : endpoint (loop n) 0 1 = -(loop n).prod := by
  simp [endpoint_formula, loop_sign]

theorem power_sum (n : ℕ) : ∑ i : Position n, powerAt i = U n * E n := by
  unfold powerAt
  rw [slot_sum, weightsWalk_sum]
  have hf := loop_value n 0
  rw [F_value,loop_sign] at hf
  simp only [loop_sign, Int.cast_neg, Int.cast_one, mul_zero, zero_mul, sub_zero, zero_add,
    mul_one, add_zero] at hf ⊢
  exact_mod_cast hf

theorem weight_sum (n : ℕ) : ∑ i : Position n, weightAt i = U n := by
  unfold weightAt
  rw [slot_sum]; exact loop_weights_sum n

theorem weight_equation (i : Position n) :
    beta i * weightAt i + weightAt (arrowTarget i) = loopDegree n := by
  have h := slot_succ (loopDegree n) (loopDegree n-vPrime n) i.isLt
  unfold beta weightAt arrowTarget
  split
  · simp only [h,add_sub_cancel]
  rename_i hi
  rw [show i.val+1 = (loop n).length by omega, slot_end, loop_endpoint] at h
  simp only [slot_zero]
  omega

theorem power_equation (i : Position n) :
    beta i * powerAt i + powerAt (arrowTarget i) =
      if i.val+1 < (loop n).length then 0 else loopDegree n * mPrime n := by
  have h := slot_succ 0 1 i.isLt
  unfold beta powerAt arrowTarget
  split
  · simp only [h,add_sub_cancel]
  rename_i hi
  rw [show i.val+1 = (loop n).length by omega, slot_end, power_endpoint] at h
  rw [← loop_prod]
  simp only [slot_zero]
  omega

theorem finalSlot_end (n : ℕ) : (finalSlot n).val+1 = (loop n).length := by
  simp [finalSlot,loop_length]

theorem target_final (n : ℕ) : arrowTarget (finalSlot n) = firstSlot n := by
  rw [arrowTarget, dite_eq_right (by rw [finalSlot_end]; omega)]
  rfl

theorem weight_first (n : ℕ) : weightAt (firstSlot n) = loopDegree n-vPrime n := rfl

theorem power_first (n : ℕ) : powerAt (firstSlot n) = 1 := rfl

theorem weight_last (n : ℕ) : weightAt (finalSlot n) = 1 := by
  unfold weightAt slot
  have h : (loop n).take (finalSlot n).val = exponents n ++ [bPrime n, (row n).den] := by
    have he : (finalSlot n).val = (exponents n).length+2 := by
      simp [finalSlot,loop]
    rw [he,loop]
    rw [List.take_length_add_append]
    rfl
  rw [h, endpoint_append, paired_endpoint]
  simp [endpoint, delta_endpoint]

end MirrorPeriods.Index
