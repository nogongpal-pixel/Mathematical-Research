import PPCubic
import TowerHarmonic

namespace Four.Tower.PrimePower.Legendre
open Four.Tower.Harmonic Finset Polynomial
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

def recip (p i : ℕ) : ZMod p := ((i:ZMod p)+1)⁻¹
def K (p k : ℕ) : (ZMod p)[X] :=
  kap (fun i => C (recip p i)) Polynomial.X k
def S (p : ℕ) : (ZMod p)[X] := ∑ i ∈ range (p/2), K p (i+1)*C (recip p i)

theorem evalK (k : ℕ) (x : ZMod p) : (K p k).eval x = kap (recip p) x k := by
  induction k with
  | zero => simp [K,kap]
  | succ k ih =>
    simp only [K] at ih ⊢
    simp only [kap,eval_mul,eval_add,eval_sub,eval_pow,eval_C,eval_natCast,eval_X,eval_one,ih]

private theorem degreeK (k : ℕ) : (K p k).natDegree ≤ 2*k := by
  induction k with
  | zero => simp [K,kap]
  | succ k ih =>
    change (((K p k * (_ - Polynomial.X)) * (_ + 1 + Polynomial.X)) *
      C (recip p k)^2).natDegree ≤ _
    have h₁ : ((k:(ZMod p)[X])-Polynomial.X).natDegree≤1 :=
      (natDegree_sub_le _ _).trans (by simp)
    have h₂ : ((k:(ZMod p)[X])+1+Polynomial.X).natDegree≤1 :=
      (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (by simp)) (by simp))
    have h₃ : (C (recip p k)^2).natDegree=0 := by rw [← map_pow,natDegree_C]
    exact natDegree_mul_le.trans ((add_le_add ((natDegree_mul_le.trans
      (add_le_add (natDegree_mul_le.trans (add_le_add ih h₁)) h₂))) h₃.le).trans (by omega))

theorem evalS (x : ZMod p) : (S p).eval x =
    ∑ i ∈ range (p/2), kap (recip p) x (i+1) * recip p i := by
  simp only [S,eval_finset_sum,eval_mul,evalK,eval_C]

private theorem zeroK {n i : ℕ} (h : n < i) : kap (recip p) (n:ZMod p) i=0 := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases e : n=i
    · simp [e,kap]
    · simp [kap,ih (by omega)]

private theorem small {i : ℕ} (hi : 0 < i) (hi' : i < p) : (i:ZMod p)≠0 :=
  mt (ZMod.natCast_eq_zero_iff _ _).mp (Nat.not_dvd_of_pos_of_lt hi hi')

theorem eval_small (_h5 : 5 < p) (n : ℕ) (hn : n≤p/2) : (S p).eval (n:ZMod p) =
    -2*∑ i ∈ range n,recip p i := by
  rw [evalS,← weighted_kap (recip p) n (fun i hi => ?_)]
  · symm;apply sum_subset (range_mono hn);intro a _ ha
    rw [zeroK (by have := mt mem_range.mpr ha;omega),zero_mul]
  · apply mul_inv_cancel₀
    simpa using small (p:=p) (i:=i+1) (by omega) (by omega)

theorem symmS (x : ZMod p) : (S p).eval (-1-x)=(S p).eval x := by
  have h (k : ℕ) : kap (recip p) (-1-x) k = kap (recip p) x k := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [kap,ih];ring
  simp only [evalS,h]

private theorem diff_ev (h5 : 5 < p) (x : ZMod p) :
    (S p).eval x - (S p).eval (x-1) = -2*x⁻¹ := by
  have H (a : ℕ) (h₀ : 0 < a) (ha : a ≤ p/2) :
      (S p).eval (a:ZMod p) - (S p).eval ((a:ZMod p)-1) = -2*(a:ZMod p)⁻¹ := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a≠0)
    rw [Nat.cast_succ,show (n:ZMod p)+1-1=n by ring,← Nat.cast_succ,
      eval_small h5 _ ha,eval_small h5 _ (by omega),sum_range_succ]
    simp only [recip,Nat.cast_succ];ring
  by_cases hx : x=0
  · subst x
    simpa using sub_eq_zero.mpr (symmS (p:=p) 0).symm
  have hv : 0 < x.val := by
    by_contra! h;apply hx;rw [← ZMod.natCast_zmod_val x,show x.val=0 by omega,Nat.cast_zero]
  by_cases ha : x.val≤p/2
  · simpa using H x.val hv ha
  · have hval := x.val_lt
    have hc : ((p-x.val:ℕ):ZMod p)=-x := by
      rw [Nat.cast_sub (by omega),ZMod.natCast_self,ZMod.natCast_zmod_val,zero_sub]
    have h := H (p-x.val) (by omega) (by omega)
    rw [hc,inv_neg,show -x= -1-(x-1) by ring,symmS,
      show -1-(x-1)-1= -1-x by ring,symmS] at h
    linear_combination -h

theorem forward_difference (h5 : 5 < p) :
    S p - (S p).comp (Polynomial.X-1) = -2*Polynomial.X^(p-2) := by
  let D := S p - (S p).comp (Polynomial.X-1) - (-2*Polynomial.X^(p-2))
  have hdeg : (S p).natDegree ≤ 2*(p/2) := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    apply natDegree_mul_le.trans
    rw [natDegree_C,add_zero]
    exact (degreeK _).trans (by have :=mem_range.mp hi;omega)
  have hd : D.natDegree < p := by
    have ho := Nat.odd_iff.mp (hp.out.odd_of_ne_two (by omega))
    apply (natDegree_sub_le _ _).trans_lt
    apply max_lt
    · apply (natDegree_sub_le _ _).trans_lt
      apply max_lt (by omega)
      apply natDegree_comp_le.trans_lt
      have h₁ : (Polynomial.X-1:(ZMod p)[X]).natDegree≤1 := (natDegree_sub_le _ _).trans (by simp)
      have h₂ := Nat.mul_le_mul hdeg h₁
      simp only [mul_one] at h₂
      omega
    · apply natDegree_mul_le.trans_lt
      simpa using (by omega : p-2<p)
  have he (x : ZMod p) : D.eval x = 0 := by
    have hi : x^(p-2)=x⁻¹ := by
      by_cases hz : x=0
      · simp [hz,show p-2≠0 by omega]
      · apply eq_inv_of_mul_eq_one_left
        rw [← pow_succ,show p-2+1=p-1 by omega,ZMod.pow_card_sub_one_eq_one hz]
    simp only [D,eval_sub,eval_comp,eval_X,eval_one,eval_mul,eval_neg,eval_ofNat,eval_pow,
      diff_ev h5 x,hi,sub_self]
  exact sub_eq_zero.mp (eq_zero_of_natDegree_lt_card_of_eval_eq_zero D Function.injective_id he
    (by simpa using hd))

end
end Four.Tower.PrimePower.Legendre
