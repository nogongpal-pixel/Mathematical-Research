import PPCenter
import PPEntries

namespace Four.Tower.PrimePower.Balance
open Centre Centered Finset

def PfaffIdentity := ∀ (n : ℕ) (a b c : ℚ), rising c n ≠ 0 → rising (c-a-b) n ≠ 0 →
  (∑ k ∈ range (n+1), rising (-(n:ℚ)) k*rising a k*rising b k /
    (fac k*rising c k*rising (1+a+b-c-n) k)) =
      rising (c-a) n*rising (c-b) n/(rising c n*rising (c-a-b) n)

theorem reflect_rising (m : ℕ) (x : ℚ) :
    rising (1+(m:ℚ)+x) m = (-1:ℚ)^m * (fac m*E (-2*height m-x) m) := by
  rw [←rise_factor,rising,←prod_range_reflect (fun i : ℕ => 1+(m:ℚ)+x+i)]
  unfold rising
  rw [show (-1:ℚ)^m = ∏ _ ∈ range m, (-1:ℚ) by simp,←prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [Nat.cast_sub (by omega : i≤m-1), Nat.cast_sub (by omega : 1≤m),Nat.cast_one]
  unfold height
  ring

theorem pfaff_fold (pf : PfaffIdentity) (m : ℕ) (a v : ℚ) (hv : v≤a-2*height m)
    (hc : rising (1+v) m ≠ 0) :
    (∑ s ∈ range (m+1), rising (-(m:ℚ)) s^2*rising a s /
      (fac s*rising (1+v) s*rising (1+(a-2*height m)-v) s)) =
      E (v-a) m * E (-2*height m-v) m / (E v m * E (a-2*height m-v) m) := by
  let b := -(m:ℚ)
  let c := 1+v
  have hd : rising (c-a-b) m ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    have hlt : (i:ℚ)<m := by exact_mod_cast mem_range.mp hi
    change c-a-b+(i:ℚ) ≠ 0
    dsimp [c,b]
    unfold height at hv
    linarith
  have hD : 1+a+b-c-m = 1+(a-2*height m)-v := by dsimp [b,c,height];ring
  have h := pf m a b c hc hd
  rw [hD] at h
  simp only [b,c] at h
  calc
    _ = _ := Eq.trans (Finset.sum_congr rfl fun i _ => by
      rw [show rising (-(m:ℚ)) i^2*rising a i =
          rising (-(m:ℚ)) i * rising a i * rising (-(m:ℚ)) i by ring]) h
    _ = _ := by
      rw [show 1+v-a=(v-a)+1 by ring,
        show 1+v- -(m:ℚ)=1+(m:ℚ)+v by ring,
        show (v-a)+1- -(m:ℚ)=1+(m:ℚ)+(v-a) by ring,reflect_rising,reflect_rising,
        show 1+v=v+1 by ring,rise_factor,rise_factor,
        show -2*height m-(v-a)=a-2*height m-v by ring]
      let Z := (-1:ℚ)^m*(fac m)^2
      have hz : Z ≠ 0 := mul_ne_zero (pow_ne_zero _ (by decide))
        (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
      apply Eq.trans _ (mul_div_mul_left _ _ hz)
      congr 1 <;> dsimp [Z] <;> ring

end Four.Tower.PrimePower.Balance
