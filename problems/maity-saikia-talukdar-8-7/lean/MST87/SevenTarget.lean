import MST87.ShortFinal
import MST87.Pairing

namespace MST87
open PowerSeries Finset
noncomputable section
namespace Seven
abbrev up := stretch 7 (by decide)
def pi0 (a : PS) := up (pick 7 0 a)
def sqr (n : ℕ) : Prop := n%7 = 1 ∨ n%7 = 2 ∨ n%7 = 4
def nsqr (n : ℕ) : Prop := n%7 = 3 ∨ n%7 = 5 ∨ n%7 = 6
def eta : PS := X * F 24
def eta3 : PS := X^3 * F 72
def C7 : PS := up eta
def D7 : PS := up eta3

def avoids (x : PS) : Prop := ∀ n : ℕ, sqr n → coeff n x = 0

lemma avoids_add {x y : PS} (hx : avoids x) (hy : avoids y) :
    avoids (x+y) := fun n h => by rw [map_add,hx n h,hy n h,add_zero]
lemma avoids_minus {x y : PS} (hx : avoids x) (hy : avoids y) :
    avoids (x-y) := fun n h => by rw [map_sub,hx n h,hy n h,sub_zero]

lemma avoids_up (x : PS) : avoids (up x) := by
  intro n h
  unfold sqr at h
  rw [up,coeff_stretch,if_neg (by omega)]

lemma avoids_mul (x : PS) {y : PS} (hy : avoids y) : avoids (up x * y) := by
  intro n hn
  rw [coeff_mul]
  refine sum_eq_zero fun p hp => ?_
  rw [mem_antidiagonal] at hp
  by_cases h : 7 ∣ p.1
  · rw [hy _ (by unfold sqr at *; omega),mul_zero]
  · rw [up,coeff_stretch,if_neg h,zero_mul]

lemma avoids_triple (h : ∀ i, nsqr i → coeff i eta=0) : avoids eta3 := by
  have hh : eta3 = stretch 3 (by decide) eta := by
    rw [eta,map_mul,stretch_X,stretch_F _ _ _ (by decide)]
    rfl
  intro n hn
  rw [hh, coeff_stretch]
  split_ifs with he
  · apply h
    unfold sqr at hn
    unfold nsqr
    omega
  · rfl

lemma avoids_double (h : avoids (eta^3)) : avoids (dbl (eta^3)) := by
  intro n hn
  rw [dbl, coeff_stretch]
  split_ifs with he
  · apply h
    unfold sqr at *
    omega
  · rfl

def rhs (e f x y : PS) : PS :=
  up (e^2+e^8*f^6)*x + up (e^2*f^8)*eta3 +
  up (e^5+e^2*f^9)*y + up (e^5*f^6)

def sectionRhs : PS := 2 * rhs eta eta3 (eta^3) (eta^6) + C7^14*D7^3

theorem sixth : (2:PS) ∣ eta^6 - dbl (eta^3) := by
  obtain ⟨b,hb⟩ := (Pairing.f2 24 (by decide)).trans
    (sub_dvd_pow_sub_pow (F 24^2) (F 48) 3)
  refine ⟨X^6*b,?_⟩
  rw [eta,dbl,map_pow,map_mul,stretch_X,stretch_F _ _ _ (by decide)]
  change _ - (X^2 * F 48)^3 = _
  linear_combination X^6 * hb

lemma rhs_zero (e : ∀ i, nsqr i → coeff i eta=0) (j : avoids (eta^3))
    (n : ℕ) (hn : sqr n) : coeff n sectionRhs ≡ 0 [ZMOD 4] := by
  have hc : avoids (C7^14 * D7^3) := by
    rw [C7,D7,← map_pow,← map_pow,← map_mul]
    exact avoids_up _
  have hr : avoids (rhs eta eta3 (eta^3) (dbl (eta^3))) :=
    avoids_add (avoids_add (avoids_add (avoids_mul _ j) (avoids_mul _ (avoids_triple e)))
      (avoids_mul _ (avoids_double j))) (avoids_up _)
  obtain ⟨b,hb⟩ := sixth
  have h : sectionRhs = 2 * rhs eta eta3 (eta^3) (dbl (eta^3)) + C7^14*D7^3 +
      4 * (up (eta^5+eta^2*eta3^9) * b) := by
    unfold sectionRhs rhs
    linear_combination 2*up (eta^5+eta^2*eta3^9)*hb
  rw [h,map_add,map_add,cn2,hr n hn,hc n hn,← map_ofNat (PowerSeries.C (R:=ℤ)) 4,coeff_C_mul]
  norm_num [Int.ModEq, Int.mul_emod]

theorem section_index (k : ℕ) :
    coeff (24*k+23) (eta^14*eta3^3) = coeff k smallForm := by
  have e : eta^14 * eta3^3 = X^23 * stretch 24 (by decide) smallForm := by
    rw [eta,eta3,smallForm,map_mul,map_pow,map_pow,stretch_F _ _ _ (by decide),
      stretch_F _ _ _ (by decide)]
    change (X*F 24)^14 * (X^3*F 72)^3 = X^23 * (F 24^14*F 72^3)
    ring
  rw [e,coeff_X_pow_mul',if_pos (by omega),Nat.add_sub_cancel,coeff_stretch,if_pos (dvd_mul_right _ _),
    Nat.mul_div_cancel_left k (by decide)]

theorem finish (e : ∀ i, nsqr i → coeff i eta=0) (j : avoids (eta^3))
    (p : (4:PS) ∣ pick 7 0 (eta^14 * eta3^3) - sectionRhs) : AllIndices t := by
  apply equiv_seven.mpr
  intro i hi n
  have key : ∃ m, 24*(49*n+i)+23 = 7*m ∧ sqr m := by
    unfold ShortSelected at hi
    rcases hi with rfl|rfl|rfl
    · exact ⟨168*n+65,by omega,by unfold sqr; omega⟩
    · exact ⟨168*n+113,by omega,by unfold sqr; omega⟩
    · exact ⟨168*n+137,by omega,by unfold sqr; omega⟩
  obtain ⟨m,hm,hs⟩ := key
  obtain ⟨b,hb⟩ := p
  have hc := congrArg (coeff m) hb
  rw [map_sub,coeff_pick,Nat.add_zero,← hm,section_index,
    ← map_ofNat (PowerSeries.C (R:=ℤ)) 4,coeff_C_mul] at hc
  norm_num at hc
  have hr := rhs_zero e j m hs
  rw [Int.ModEq] at hr ⊢
  omega

end Seven

end
end MST87
