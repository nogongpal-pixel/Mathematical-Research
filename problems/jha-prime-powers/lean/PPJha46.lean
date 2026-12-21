import PPDiscreteLegendre

namespace Four.Tower.PrimePower.Legendre
open Four.Tower.Harmonic Finset Polynomial
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]
private abbrev first (k : ℕ) (x : ZMod p) := (K p k).derivative.eval x
private abbrev second (k : ℕ) (x : ZMod p) := (K p k).derivative.derivative.eval x

private theorem step (i : ℕ) (x : ZMod p) :
    let f := ((i:ZMod p)-x)*(i+1+x)
    (first (i+1) x = (first i x*f - (1+2*x)*(K p i).eval x)*recip p i^2) ∧
    (second (i+1) x = (second i x*f - 2*(1+2*x)*first i x -
      2*(K p i).eval x)*recip p i^2) := by
  have hk : K p (i+1) = K p i *((i:(ZMod p)[X])-Polynomial.X)*((i:(ZMod p)[X])+1+Polynomial.X)*
      C (recip p i^2) := by simp only [K,kap,map_pow]
  constructor <;> dsimp only [first,second] <;> rw [hk] <;>
    simp only [derivative_mul, derivative_sub, derivative_add, derivative_X, derivative_C,
       derivative_natCast,derivative_one,derivative_zero,eval_mul,
       eval_add,eval_sub,eval_X,eval_C,eval_one,eval_zero,eval_natCast] <;> ring

private theorem small {i : ℕ} (hi : 0 < i) (hi' : i < p) : (i:ZMod p)≠0 :=
  mt (ZMod.natCast_eq_zero_iff _ _).mp (Nat.not_dvd_of_pos_of_lt hi hi')

private theorem degree_zero (i : ℕ) : (K p (i+1)).eval 0 = 0 := by
  rw [evalK]
  induction i with
  | zero => simp [kap]
  | succ i ih => rw [kap,ih];ring

private theorem jets_zero (_h5 : 5 < p) (i : ℕ) (hi : i<p/2) :
    first (i+1) (0:ZMod p) = -recip p i ∧
    second (i+1) (0:ZMod p) = -2*recip p i^2 := by
  induction i with
  | zero =>
    simp only [first,second,K,kap,recip,Nat.cast_zero,zero_add,inv_one,map_one,one_pow,
      one_mul,mul_one,derivative_mul,derivative_sub,derivative_add,derivative_X,
      derivative_one,derivative_zero,eval_mul,eval_add,eval_sub,eval_X,eval_one,
      eval_zero]
    constructor <;> ring
  | succ i ih =>
    obtain ⟨ha,hb⟩ := ih (by omega)
    have h := step (i+1) (0:ZMod p)
    simp only [ha,hb,degree_zero,Nat.cast_succ,mul_zero,sub_zero,add_zero] at h
    rw [h.1,h.2]
    have h₁ : (i:ZMod p)+1≠0 := by simpa using small (p:=p) (i:=i+1) (by omega) (by omega)
    have h₂ : (i:ZMod p)+1+1≠0 := by simpa using small (p:=p) (i:=i+1+1) (by omega) (by omega)
    simp only [recip,Nat.cast_succ]
    constructor <;> field_simp
    ring

def odd2 (p k : ℕ) : ZMod p := ∑ i ∈ range k,(2*(i:ZMod p)+1)⁻¹^2

private theorem hmid (h5 : 5 < p) : 2*((p/2:ℕ):ZMod p)+1=0 := by
  have hodd := Nat.odd_iff.mp (hp.out.odd_of_ne_two (by omega))
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,ZMod.natCast_self] using
    congrArg (fun n : ℕ => (n:ZMod p)) (show 2*(p/2)+1=p by omega)

private theorem jets_mid (h5 : 5 < p) (k : ℕ) (hk : k≤p/2) :
    first k ((p/2:ℕ):ZMod p)=0 ∧
    second k ((p/2:ℕ):ZMod p)= -8*odd2 p k*(K p k).eval ((p/2:ℕ):ZMod p) := by
  let m : ZMod p := (p/2:ℕ)
  have hm : 2*m+1=0 := hmid h5
  induction k with
  | zero => simp [first,second,K,kap,odd2]
  | succ i ih =>
    obtain ⟨ha,hb⟩ := ih (by omega)
    change second i m = -8*odd2 p i*(K p i).eval m at hb
    have h := step i m
    dsimp only at h
    simp only [show 1+2*m=0 by linear_combination hm,zero_mul,sub_zero,mul_zero] at h
    change first (i+1) m=0 ∧ second (i+1) m= -8*odd2 p (i+1)*(K p (i+1)).eval m
    have hq : 2*(i:ZMod p)+1≠0 := by
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] using
        small (p:=p) (i:=2*i+1) (by omega) (by omega)
    have hf : 4*(((i:ZMod p)-m)*(i+1+m)) = (2*(i:ZMod p)+1)^2 := by
      linear_combination (norm:=ring_nf) -(2*m+1)*hm
    rw [h.1,h.2,ha,hb,show odd2 p (i+1)=odd2 p i+(2*(i:ZMod p)+1)⁻¹^2 by
      simp only [odd2,sum_range_succ]]
    have hK : (K p (i+1)).eval m = (K p i).eval m*((i:ZMod p)-m)*(i+1+m)*recip p i^2 := by
      simp only [evalK,kap]
    rw [hK]
    constructor
    · ring
    · let w : ZMod p := 2*i+1
      have hI : w⁻¹*w=1 := inv_mul_cancel₀ hq
      change 4*(((i:ZMod p)-m)*(i+1+m))=w^2 at hf
      change _ = -8*(odd2 p i+w⁻¹^2)*_
      linear_combination (norm:=ring_nf) 2*(K p i).eval m*(recip p i)^2*
        (w⁻¹^2*hf + (w⁻¹*w+1)*hI)

private theorem d2S (x : ZMod p) : (S p).derivative.derivative.eval x =
    ∑ i ∈ range (p/2), second (i+1) x * recip p i := by
  simp only [S,derivative_sum,derivative_mul,derivative_C,mul_zero,add_zero,eval_finset_sum,
    eval_mul,eval_C,second]

private theorem diff_second (h5 : 5 < p) (x : ZMod p) (hx : x≠0) :
    (S p).derivative.derivative.eval x - (S p).derivative.derivative.eval (x-1) =
      -12*x⁻¹^3 := by
  have h := congrArg (fun P : (ZMod p)[X] => P.derivative.derivative.eval x)
    (forward_difference (p:=p) h5)
  simp only [derivative_sub,derivative_comp,derivative_X,derivative_one,sub_zero,one_mul,
    mul_one,derivative_mul,derivative_neg,derivative_ofNat,neg_zero,derivative_C,zero_mul,
    zero_add,derivative_pow,eval_sub,eval_comp,eval_X,eval_one,
    eval_mul,eval_neg,eval_pow,eval_ofNat,eval_C] at h
  have h₂ : ((p-2:ℕ):ZMod p) = -2 := by rw [Nat.cast_sub (by omega),ZMod.natCast_self];norm_num
  have h₃ : ((p-2-1:ℕ):ZMod p) = -3 := by
    rw [show p-2-1=p-3 by omega,Nat.cast_sub (by omega),ZMod.natCast_self];norm_num
  have hpow : x^(p-2-1-1)=x⁻¹^3 := by
    apply (mul_left_cancel₀ (pow_ne_zero 3 hx))
    rw [←pow_add,show 3+(p-2-1-1)=p-1 by omega,ZMod.pow_card_sub_one_eq_one hx,←mul_pow,
      mul_inv_cancel₀ hx,one_pow]
  rw [h₂,h₃,hpow] at h
  linear_combination h

theorem jha_4_6 (h5 : 5 < p) :
    2*(∑ i ∈ range (p/2), (K p (i+1)).eval ((p/2:ℕ):ZMod p)*odd2 p (i+1)*recip p i) =
      -7*Rat.zmodOf p (_root_.bernoulli (p-3)) := by
  let m := p/2
  have J (n : ℕ) (hn : n≤m) :
      (S p).derivative.derivative.eval (n:ZMod p) =
      (S p).derivative.derivative.eval 0 -12*∑ i ∈ range n,recip p i^3 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h₁ : ((n+1:ℕ):ZMod p)≠0 := small (by omega) (by dsimp [m] at hn;omega)
      have h := diff_second h5 _ h₁
      simp only [Nat.cast_succ,add_sub_cancel_right] at h
      rw [sum_range_succ,Nat.cast_succ]
      change _ - _ = -12*recip p n^3 at h
      linear_combination h + ih (by omega)
  have h₁ := J m le_rfl
  rw [d2S,d2S] at h₁
  have a := sum_congr (s₁:=range (p/2)) rfl (fun i hi => congrArg (fun z : ZMod p => z*recip p i)
    ((jets_mid h5 (i+1) (by have _ := mem_range.mp hi; dsimp [m] at *;omega)).2))
  have b := sum_congr (s₁:=range (p/2)) rfl (fun i hi => congrArg (fun z : ZMod p => z*recip p i)
    ((jets_zero h5 i (mem_range.mp hi)).2))
  let B := Rat.zmodOf p (_root_.bernoulli (p-3))
  have c : ∑ i ∈ range m,recip p i^3 = -2*B := Cubic.half_cubic_bernoulli h5
  dsimp only at a b
  dsimp only [m] at h₁
  rw [a,b] at h₁
  have a' : ∑ i ∈ range m, -8*odd2 p (i+1)*(K p (i+1)).eval ((p/2:ℕ):ZMod p)*recip p i =
      -8*∑ i ∈ range m, (K p (i+1)).eval ((p/2:ℕ):ZMod p)*odd2 p (i+1)*recip p i := by
    rw [mul_sum];apply sum_congr rfl;intros;ring
  have b' : ∑ i ∈ range m, -2*recip p i^2*recip p i =
      -2*∑ i ∈ range m,recip p i^3 := by
    rw [mul_sum];apply sum_congr rfl;intros;ring
  rw [a',b',c] at h₁
  have h₄ : (4:ZMod p)≠0 := by simpa using small (p:=p) (i:=4) (by omega) (by omega)
  apply mul_left_cancel₀ h₄
  linear_combination -h₁
end
end Four.Tower.PrimePower.Legendre
