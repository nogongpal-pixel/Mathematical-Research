import PPPfaffFold
import PPBalanceEightDef

namespace Four.Tower.PrimePower.Balance
open Centre Centered Finset

private theorem eight_fold (pf : PfaffIdentity) (m : ℕ) (v : ℚ) (hv : -height m≤v)
    (hc : rising (1+v) m ≠ 0) :
    ∑ s ∈ range (m+1), F8 m s v =
      E (v-3*height m) m * E (-6*height m-v) m /
        (E v m * E (-3*height m-v) m) := by
  let a := 3*height m
  let b := 1/2-5*height m
  let c := 1+v
  have hd : rising (c-a-b) m ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    change c-a-b+(i:ℚ) ≠ 0
    dsimp [c,a,b]
    have hm : 0 < height m := by unfold height;positivity
    have hi : 0 ≤ (i:ℚ) := by positivity
    linarith
  have hD : 1+a+b-c-m = 1-3*height m-v := by dsimp [a,b,c,height];ring
  have h := pf m a b c hc hd
  rw [hD] at h
  calc
    _ = _ := Eq.trans (Finset.sum_congr rfl fun i _ => by
      unfold F8
      dsimp [c,a,b]
      ring) h
    _ = _ := by
      rw [show c-a-b=1+(m:ℚ)+(v+height m) by dsimp [c,a,b,height];ring,
        show c-b=1+(m:ℚ)+(v+4*height m) by dsimp [c,b,height];ring,
        show c-a=(v-3*height m)+1 by dsimp [c,a];ring, reflect_rising,reflect_rising,
        show c=v+1 by dsimp [c];ring,rise_factor,rise_factor,
        show -2*height m-(v+height m) = -3*height m-v by ring,
        show -2*height m-(v+4*height m) = -6*height m-v by ring]
      let Z := (-1:ℚ)^m*(fac m)^2
      have hz : Z ≠ 0 := mul_ne_zero (pow_ne_zero _ (by decide))
        (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
      apply Eq.trans _ (mul_div_mul_left _ _ hz)
      congr 1 <;> dsimp [Z] <;> ring

private theorem E_negative_large (m : ℕ) (x : ℚ) (hx : (m:ℚ)<x) :
    E (-x) m ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  have ht : (i:ℚ)+1 ≤ m := by
    exact_mod_cast (show i+1≤m by have := mem_range.mp hi;omega)
  change 1+(-x)/((i:ℚ)+1) ≠ 0
  intro he
  field_simp at he
  linarith

/-- The terminating balance average for row VIII has a closed product form. -/
theorem eight_closed_eval (pf : PfaffIdentity) (m : ℕ) :
    let h := height m
    (∑ s ∈ range (m+1), (-F8 m s 0+3*F8 m s (-h)))/2 =
      (3*(E (-(4*h)) m*E (-(5*h)) m/(E (-h) m*E (-(2*h)) m))-E (-(6*h)) m)/2 := by
  let h := height m
  have hh : (m:ℚ)<h := by dsimp [h,height];linarith
  have hn0 : 0 ≤ (m:ℚ) := by positivity
  have hh0 : 0<h := by linarith
  have fnz : fac m ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have r0 : rising 1 m = fac m := by simpa [E] using rise_factor 0 m
  have rc : rising (1+ -h) m ≠ 0 := by
    rw [add_comm,rise_factor]
    exact mul_ne_zero fnz (E_negative_large m h hh)
  have e0 := eight_fold pf m 0 (by change -h≤0;linarith) (by simpa [r0] using fnz)
  have e1 := eight_fold pf m (-h) le_rfl rc
  change _ = E (0-3*h) m * E (-6*h-0) m / (E 0 m * E (-3*h-0) m) at e0
  simp only [zero_sub,sub_zero,show E 0 m=1 by simp [E],one_mul,neg_mul] at e0
  have nn := E_negative_large m (3*h) (by linarith)
  rw [mul_comm, mul_div_cancel_right₀ _ nn] at e0
  change _ = E (-h-3*h) m * E (-6*h- -h) m / (E (-h) m * E (-3*h- -h) m) at e1
  rw [show -h-3*h= -(4*h) by ring,show -6*h- -h= -(5*h) by ring,
    show -3*h- -h= -(2*h) by ring] at e1
  change _=_
  rw [sum_add_distrib, sum_neg_distrib, ←mul_sum,e0,e1]
  ring

end Four.Tower.PrimePower.Balance
