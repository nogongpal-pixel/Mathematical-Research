import Std

/-! # Linear drift with a bound on all partial noise sums

Let A be a nonnegative integer count, D a common denominator, P the
scaled conditional mean of each increment, and Z its accumulated
centered noise. If |Z| ≤ DT then U = DA − Z + DT dominates DA.
The lower drift estimate gives k Uᵢ₊₁ ≥ (k−C) Uᵢ + D gainᵢ. -/

namespace QueensSwitch

def reward (early gain i : Nat) := if i < early then gain else 0

private theorem iterate {n k q gain early : Nat} {U : Nat → Nat} (survive : q ≤ k)
    (step : ∀ i < n, q*U i + reward early gain i ≤ k*U (i+1)) :
    gain * min n early * q^n ≤ k^(n+1) * U n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih (fun i hi => step i (by omega))
    have add : gain * min (n+1) early = gain * min n early + reward early gain n := by
      by_cases h : n < early
      · rw [Nat.min_eq_left h,Nat.min_eq_left (Nat.le_of_lt h),reward,if_pos h,Nat.mul_succ]
      rw [Nat.min_eq_right (by omega),Nat.min_eq_right (by omega),reward,if_neg h,Nat.add_zero]
    calc
      _ = (gain * min n early * q^n) * q + reward early gain n * q^(n+1) := by
        rw [add,Nat.add_mul,Nat.pow_succ, Nat.mul_assoc (gain * min n early)]
      _ ≤ (k^(n+1) * U n) * q + reward early gain n * k^(n+1) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ prev)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left survive _))
      _ = k^(n+1) * (q*U n + reward early gain n) := by rw [Nat.mul_add]; ac_rfl
      _ ≤ k^(n+1) * (k*U (n+1)) := Nat.mul_le_mul_left _ (step n (by omega))
      _ = _ := by rw [Nat.pow_succ k (n+1), Nat.mul_assoc]

theorem drift_bound {n k C early gain D T goal : Nat} {A : Nat → Nat} {P Z : Nat → Int}
    (large : C ≤ k) (kp : 0 < k) (mass : 0 < D)
    (drift : ∀ i < n, ((D * reward early gain i : Nat):Int) ≤
      (k:Int) * P i + (C:Int) * ((D * A i : Nat):Int))
    (increments : ∀ i < n, Z (i+1) - Z i =
      (D:Int) * ((A (i+1):Int) - A i) - P i)
    (quiet : ∀ i ≤ n, (Z i).natAbs ≤ D*T)
    (target : k^(n+1)*(goal + 2*T) ≤ gain * min n early * (k-C)^n) :
    goal ≤ A n := by
  let U := fun i => (((D*A i:Nat):Int) - Z i + ((D*T:Nat):Int)).toNat
  have Ueq (i : Nat) (hi : i ≤ n) :
      (U i : Int) = ((D*A i:Nat):Int) - Z i + ((D*T:Nat):Int) := by
    have := quiet i hi
    exact Int.toNat_of_nonneg (by omega)
  have step (i : Nat) (hi : i < n) :
      (k-C)*U i + reward early (D*gain) i ≤ k*U (i+1) := by
    have d := drift i hi
    have u := Ueq i (by omega)
    have v := Ueq (i+1) hi
    have s := increments i hi
    rw [Int.mul_sub,← Int.ofNat_mul,← Int.ofNat_mul] at s
    have inc : (U (i+1):Int) - U i = P i := by omega
    have cterm : (C:Int) * ((D * A i : Nat):Int) ≤ (C:Int) * U i :=
      Int.mul_le_mul_of_nonneg_left (by have := quiet i (Nat.le_of_lt hi); omega) (by omega)
    have step' := congrArg (fun z => (k:Int)*z) inc
    change (k:Int) * ((U (i+1):Int) - U i) = (k:Int) * P i at step'
    rw [Int.mul_sub] at step'
    have eq : reward early (D*gain) i = D * reward early gain i := by
      unfold reward; split <;> simp
    rw [eq,← Int.ofNat_le,Int.ofNat_add,Int.ofNat_mul (k-C),Int.ofNat_sub large,
      Int.sub_mul,Int.ofNat_mul k]
    omega
  have low := iterate (Nat.sub_le k C) step
  have high : U n ≤ D * (A n + 2*T) := by
    have eq := Ueq n (Nat.le_refl _)
    have := quiet n (Nat.le_refl _)
    rw [Nat.mul_add,Nat.mul_left_comm D 2]
    omega
  have bound : D*(k^(n+1)) * (goal + 2*T) ≤ D*(k^(n+1)) * (A n + 2*T) := by
    calc
      _ = D * (k^(n+1) * (goal + 2*T)) := by ac_rfl
      _ ≤ D * (gain * min n early * (k-C)^n) := Nat.mul_le_mul_left _ target
      _ = D*gain * min n early * (k-C)^n := by ac_rfl
      _ ≤ _ := low
      _ ≤ k^(n+1) * (D * (A n + 2*T)) := Nat.mul_le_mul_left _ high
      _ = _ := by ac_rfl
  have := Nat.le_of_mul_le_mul_left bound (Nat.mul_pos mass (Nat.pow_pos kp))
  omega

#print axioms drift_bound
end QueensSwitch
