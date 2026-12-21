import Four.W4Ops

/-! # Coefficients of truncated words as increasing colored sums -/
noncomputable section
namespace Four.WeightFour
open Finset
variable {K : Type*} [Field K] {p : ℕ}

def block (s : ℕ) (a : K) (f : ℕ → K) (n : ℕ) : K :=
  (a^n)⁻¹ * (∑ j ∈ range n, f j * a^j) / (n:K)^s

theorem block_one (a : K) (f : ℕ → K) : block 1 a f = op a f := by
  funext n
  simp only [block,op,pow_one]

theorem block_succ (s : ℕ) (a : K) (f : ℕ → K) :
    block (s+1) a f = kk (block s a f) := by
  funext n
  simp only [block,kk,pow_succ,div_div]

variable {i ζ : K}
private lemma phase_mod (hi : i^2 = -1) (n : ℕ) : i ^ (n%4) = i^n := by
  have h4 : i^4 = 1 := by rw [show 4=2*2 by decide, pow_mul,hi]; norm_num
  calc
    _ = i^(n%4 + 4*(n/4)) := by rw [pow_add,pow_mul,h4,one_pow,mul_one]
    _ = _ := by rw [Nat.mod_add_div]

private lemma phase_add (hi : i^2 = -1) (a b : ZMod 4) :
    i^(a+b).val = i^a.val * i^b.val := by
  rw [ZMod.val_add, phase_mod hi,pow_add]

private lemma phase_mul (hi : i^2 = -1) (n : ℕ) (a : ZMod 4) :
    i^((n:ZMod 4)*a).val = (i^a.val)^n := by
  conv_lhs => rw [← ZMod.natCast_zmod_val a, ← Nat.cast_mul, ZMod.val_natCast, phase_mod hi]
  rw [mul_comm,pow_mul]

theorem roots [Fact p.Prime] (hp : 5 < p) (i : K) (hi : i^2 = -1) :
    ∃ ζ : K, ζ^2 = -1 ∧ ζ^p = -i ∧ ∀ n : ℕ, ζ^n = i^(rho p n).val := by
  have hp4 : (p:ZMod 4) = 1 ∨ (p:ZMod 4) = 3 := by
    have h := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    obtain ⟨k,hk⟩ := h
    have ha := ZMod.val_natCast 4 p
    rw [← ZMod.natCast_zmod_val (p:ZMod 4), ha]
    rcases (show p%4 = 1 ∨ p%4 = 3 by omega) with hl|hl
    · simp [hl]
    · right; rw [hl]; norm_num
  refine ⟨i^(-(p:ZMod 4)).val,?_,?_,?_⟩
  · rw [← phase_mul hi]
    rcases hp4 with h|h <;> rw [h] <;> exact hi
  · rw [← phase_mul hi]
    have h : (p:ZMod 4)* -(p:ZMod 4) = 3 := by
      rcases hp4 with h|h <;> rw [h] <;> decide
    rw [h,show (3:ZMod 4).val = 2+1 by decide,pow_succ,hi,neg_mul,one_mul]
  · intro n
    rw [← phase_mul hi,rho,mul_comm]

private lemma phase_sub (hi : i^2 = -1) (a b : ZMod 4) :
    i^(a-b).val = (i^b.val)⁻¹ * i^a.val := by
  have h : i ≠ 0 := fun h => by simp [h] at hi
  apply mul_left_cancel₀ (pow_ne_zero b.val h)
  rw [← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ h),one_mul, ← phase_add hi, add_sub_cancel]

private lemma reverse_order (p : ℕ) (F : ℕ → ℕ → K) :
    (∑ n ∈ range p, ∑ j ∈ range n, F j n) =
      ∑ j ∈ range p, ∑ n ∈ Ico (j+1) p, F j n := by
  have h (n : ℕ) (hn : n ∈ range p) :
      range n = (range p).filter (fun j => j < n) := by
    rw [mem_range] at hn
    ext j
    simp only [mem_filter,mem_range]
    omega
  have g (j : ℕ) :
      Ico (j+1) p = (range p).filter (fun n => j < n) := by
    ext n
    simp only [mem_filter,mem_Ico,mem_range]
    omega
  refine Eq.trans (sum_congr rfl (fun n hn => congrArg (fun s => ∑ j ∈ s, F j n) (h n hn))) ?_
  simp only [g,sum_filter]
  rw [sum_comm]

private lemma word_step (hi : i^2 = -1) (hζ : ∀ n : ℕ, ζ^n = i^(rho p n).val)
    (s e v : ℕ) (f g : ℕ → K) :
    (∑ n ∈ range p, block s (ζ^e) f n * (ζ^v)^n * g n) =
    ∑ j ∈ range p, f j * (ζ^e)^j *
      (∑ n ∈ Ico (j+1) p, i^((v:ZMod 4)*rho p n-e*rho p n).val / (n:K)^s * g n) := by
  simp only [block,mul_sum,div_eq_mul_inv,sum_mul]
  rw [reverse_order]
  refine sum_congr rfl (fun j _ => sum_congr rfl (fun n _ => ?_))
  have he (x : ℕ) : i ^ ((x:ZMod 4)*rho p n).val = (ζ ^ x)^n := by
    rw [phase_mul hi,← hζ,← pow_mul,← pow_mul,mul_comm]
  rw [phase_sub hi,he,he]
  ring

private lemma word_seed [Fact p.Prime] (e : ℕ) (g : ℕ → K) :
    (∑ j ∈ range p, seed j * (ζ^e)^j * g j) = g 0 := by
  simp [seed,ite_mul, (Fact.out : p.Prime).pos]


private lemma sum_labels (p : ℕ) (S : Finset ℕ) (F : ℕ → ℕ → K) :
    (∑ a ∈ range 4, ∑ j ∈ S with rho p j = a, F a j) =
    ∑ j ∈ S, F (rho p j).val j := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single_of_mem (rho p j).val (mem_range.mpr (ZMod.val_lt _))]
  · rw [ZMod.natCast_zmod_val, if_pos rfl]
  · intro a ha ne
    refine if_neg fun h => ne ?_
    rw [h,ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp ha)]

variable [Fact p.Prime] [Algebra (ZMod p) K]

theorem word1 (hi : i^2 = -1) (hζ : ∀ n : ℕ, ζ^n = i^(rho p n).val)
    (s e₁ v : ℕ) :
    pt p (block s (ζ^e₁) seed) (ζ^v) =
    ∑ a ∈ range 4, i^((e₁:ZMod 4)*(0-a)+v*a).val *
      algebraMap (ZMod p) K (H1 p s a) := by
  have h := word_step hi hζ s e₁ v seed (fun _ => 1)
  rw [word_seed] at h
  simp only [mul_one,zero_add] at h
  rw [pt,h]
  simp only [H1,map_sum,map_div₀,map_one,map_pow,map_natCast,mul_sum]
  rw [sum_labels]
  simp only [ZMod.natCast_zmod_val]
  refine sum_congr rfl fun j _ => ?_
  rw [show (v:ZMod 4)*rho p j-e₁*rho p j = e₁*(0-rho p j)+v*rho p j by ring]
  ring

theorem word2 (hi : i^2 = -1) (hζ : ∀ n : ℕ, ζ^n = i^(rho p n).val)
    (s t e₁ e₂ v : ℕ) :
    pt p (block t (ζ^e₂) (block s (ζ^e₁) seed)) (ζ^v) =
    ∑ a ∈ range 4, ∑ b ∈ range 4, i^((e₁:ZMod 4)*(0-a)+e₂*(a-b)+v*b).val *
      algebraMap (ZMod p) K (H2 p s t a b) := by
  have h := word_step hi hζ t e₂ v (block s (ζ^e₁) seed) (fun _ => 1)
  rw [word_step hi hζ s e₁ e₂, word_seed] at h
  simp only [mul_one,zero_add,mul_sum] at h
  rw [pt,h]
  simp only [H2,map_sum,map_div₀,map_one,map_mul,map_pow,map_natCast,mul_sum]
  conv_rhs =>
    enter [2,a]
    rw [sum_comm]
  simp_rw [sum_labels]
  simp only [ZMod.natCast_zmod_val]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [show (e₁:ZMod 4)*(0-rho p j)+e₂*(rho p j-rho p k)+v*rho p k =
       (e₂*rho p j-e₁*rho p j)+(v*rho p k-e₂*rho p k) by ring, phase_add hi]
  ring

theorem word3 (hi : i^2 = -1) (hζ : ∀ n : ℕ, ζ^n = i^(rho p n).val)
    (s t u e₁ e₂ e₃ v : ℕ) :
    pt p (block u (ζ^e₃) (block t (ζ^e₂) (block s (ζ^e₁) seed))) (ζ^v) =
    ∑ a ∈ range 4, ∑ b ∈ range 4, ∑ c ∈ range 4,
      i^((e₁:ZMod 4)*(0-a)+e₂*(a-b)+e₃*(b-c)+v*c).val *
      algebraMap (ZMod p) K (H3 p s t u a b c) := by
  have h := word_step hi hζ u e₃ v (block t (ζ^e₂) (block s (ζ^e₁) seed)) (fun _ => 1)
  rw [word_step hi hζ t e₂ e₃,word_step hi hζ s e₁ e₂, word_seed] at h
  simp only [mul_one,zero_add,mul_sum] at h
  rw [pt,h]
  simp only [H3,map_sum,map_div₀,map_one,map_mul,map_pow,map_natCast,mul_sum]
  conv_rhs =>
    enter [2,a,2,b]
    rw [sum_comm]
  conv_rhs =>
    enter [2,a]
    rw [sum_comm]
  conv_rhs =>
    enter [2,a,2,j,2,b]
    rw [sum_comm]
  simp_rw [sum_labels]
  simp only [ZMod.natCast_zmod_val]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  rw [show (e₁:ZMod 4)*(0-rho p j)+e₂*(rho p j-rho p k)+e₃*(rho p k-rho p l)+v*rho p l =
       (e₂*rho p j-e₁*rho p j)+((e₃*rho p k-e₂*rho p k)+(v*rho p l-e₃*rho p l)) by ring,
       phase_add hi,phase_add hi _ (v*rho p l-e₃*rho p l)]
  ring

end Four.WeightFour
end
