import PPBalance
import PPPfaffFold
noncomputable section
namespace Four.Tower.PrimePower.Balance
open Centre Centered Finset
variable {p : ℕ} [Fact p.Prime]

private theorem eval_sum (pf : PfaffIdentity) (m : ℕ) (v : ℚ) (hv : v≤0)
    (hc : rising (1+v) m ≠ 0) :
    ∑ s ∈ range (m+1), F m s v =
      E (v-3*height m) m * E (-2*height m-v) m /
        (E v m * E (height m-v) m) := by
  have hh : 0<height m := by unfold height; positivity
  have eq := pfaff_fold pf m (3*height m) v (by linarith) hc
  simpa only [F,show 3*height m-2*height m=height m by ring] using eq

/-- Closed evaluation of the positive row given the finite Pfaff identity. -/
theorem positive_closed_of_pfaff (pf : PfaffIdentity) (h5 : 5<p) :
    let m := half p 1
    let h := height m
    Reduced p ((E (-(3*h)) m*E (-(2*h)) m/E h m + E (-(4*h)) m/E (2*h) m)/2)
      (∑ s ∈ range (p/2+1), (canonicalRow p .VII).pos 1 s) := by
  let m := half p 1
  let h := height m
  have p0 := positive_average (p:=p) h5
  have hm : p/2=m := by simp [m,half]
  change Reduced p ((∑ s ∈ range (p/2+1), (F m s 0+F m s (-h)))/2) _ at p0
  rw [hm,sum_add_distrib] at p0
  have e0 : E 0 m = 1 := by simp [E]
  have fnz : fac m ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hrising : rising 1 m = fac m := by simpa [E] using rise_factor 0 m
  have hh0 : 0 < h := by dsimp [h,height]; positivity
  have hn : E (-h) m ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    have ht : (i:ℚ)+1 ≤ m := by exact_mod_cast (show i+1≤m by have := mem_range.mp hi;omega)
    change 1+(-h)/((i:ℚ)+1) ≠ 0
    intro he
    field_simp at he
    dsimp [h,height] at he
    linarith
  have hN : rising (1+-h) m ≠ 0 := by rw [add_comm,rise_factor]; exact mul_ne_zero fnz hn
  have hv := eval_sum pf m 0 le_rfl (by simpa [hrising] using fnz)
  have hw := eval_sum pf m (-h) (by linarith) hN
  change _ = E (0-3*h) m * E (-2*h-0) m / (E 0 m * E (h-0) m) at hv
  simp only [zero_sub,sub_zero,e0,one_mul,neg_mul] at hv
  change _ = E (-h-3*h) m * E (-2*h- -h) m / (E (-h) m * E (h- -h) m) at hw
  rw [show -h-3*h=-(4*h) by ring,show -2*h- -h= -h by ring,
    show h- -h=2*h by ring,mul_comm (E (-h) m),mul_div_mul_right _ _ hn] at hw
  rw [hv,hw] at p0
  simpa only [hm,m,h] using p0

end Four.Tower.PrimePower.Balance

