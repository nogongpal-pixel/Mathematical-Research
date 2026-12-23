import MST87.SevenTarget
import MST87.JacobiProof

namespace MST87
open PowerSeries Finset
noncomputable section
namespace Seven

def proj (i : ℕ) (a : PS) : PS := PowerSeries.mk fun n => if n%7 = i then coeff n a else 0
@[simp] lemma coeff_proj (n i : ℕ) (a : PS) :
    coeff n (proj i a) = if n%7 = i then coeff n a else 0 := coeff_mk _ _

def Mono (i : ℕ) (a : PS) : Prop := ∀ n, n%7 ≠ i → coeff n a = 0

lemma mono_proj (i : ℕ) (a : PS) : Mono i (proj i a) :=
  fun n h => by rw [coeff_proj, if_neg h]

variable {i j : ℕ} {a b : PS}

lemma Mono.neg (h : Mono i a) : Mono i (-a) :=
  fun n hn => by rw [map_neg,h _ hn,neg_zero]

lemma Mono.add (h : Mono i a) (g : Mono i b) : Mono i (a+b) :=
  fun n hn => by rw [map_add,h _ hn,g _ hn,add_zero]

lemma Mono.mul (h : Mono i a) (g : Mono j b) : Mono ((i+j)%7) (a*b) := by
  intro n hn
  rw [coeff_mul]
  refine sum_eq_zero fun p hp => ?_
  rw [mem_antidiagonal] at hp
  by_cases e : p.1%7 = i
  · have f : p.2%7 ≠ j := fun hj => hn (by rw [←hp,Nat.add_mod,e,hj])
    rw [g _ f,mul_zero]
  · rw [h _ e,zero_mul]

lemma Mono.cmul (h : Mono i a) (k : ℕ) : Mono i (k*a) := by
  intro n hn
  rw [←map_natCast (PowerSeries.C (R:=ℤ)) k, coeff_C_mul,h _ hn,mul_zero]

lemma Mono.one : Mono 0 1 := by
  intro n hn
  rw [coeff_one, if_neg (by omega)]

lemma Mono.pow (h : Mono i a) (k : ℕ) : Mono ((i*k)%7) (a^k) := by
  induction k with
  | zero => simpa using Mono.one
  | succ k ih =>
    rw [pow_succ,Nat.mul_succ,←Nat.mod_add_mod]
    exact ih.mul h

lemma Mono.this (h : Mono i a) : proj i a = a := by
  ext n
  rw [coeff_proj]
  split_ifs with hn
  · rfl
  · exact (h n hn).symm

lemma Mono.other (h : Mono i a) (hij : i ≠ j) : proj j a = 0 := by
  ext n
  rw [coeff_proj,map_zero]
  split_ifs with hn
  · exact h n (hn ▸ Ne.symm hij)
  · rfl

lemma proj_add (i : ℕ) (a b : PS) : proj i (a+b) = proj i a + proj i b := by
  ext n
  simp [ite_add_ite]

lemma proj_neg (i : ℕ) (a : PS) : proj i (-a) = -proj i a := by
  ext n
  by_cases h : n%7=i <;> simp [h]

lemma proj_up (a : PS) : proj 0 a = pi0 a := by
  ext n
  rw [coeff_proj,pi0,up,coeff_stretch,coeff_pick,add_zero]
  split_ifs with hn hm
  · rw [Nat.mul_div_cancel' hm]
  all_goals omega

def base : PS := X^49 * F (24*49)
def piece (i : ℕ) := -proj i eta

theorem base_mono : Mono 0 base := by
  have e : base = stretch 49 (by decide) eta := by
    rw [base,eta,map_mul,stretch_X,stretch_F _ _ _ (by decide),Nat.mul_comm 49 24]
  intro n h
  rw [e,coeff_stretch,if_neg (by omega)]

theorem piece_mono (i : ℕ) : Mono i (piece i) := (mono_proj _ _).neg
theorem jacobi_zero : proj 0 ((-eta)^3) = 7 * base^3 := by
  ext n
  rw [show (-eta)^3 = -(eta^3) by ring,coeff_proj,map_neg,
    ←map_ofNat (PowerSeries.C (R:=ℤ)) 7,coeff_C_mul]
  split_ifs with h
  · rw [eta,Jacobi.zero n h,base]; norm_num
  · rw [(show Mono 0 (base^3) from base_mono.pow 3) _ h,mul_zero]

theorem jacobi_one : proj 1 ((-eta)^3) = 0 := by
  ext n
  rw [show (-eta)^3 = -(eta^3) by ring,coeff_proj,map_zero,map_neg]
  split_ifs with h
  · rw [eta,Jacobi.support n (.inl h),neg_zero]
  · rfl

end Seven

end
end MST87
