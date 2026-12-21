import Four.W4Words
import Four.W4Factor

/-! # Evaluations of the short words in the transformed boundary terms -/
noncomputable section
namespace Four.WeightFour
open Finset
variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] {i ζ : K}

private theorem small_phase (hi : i^2 = -1) (x : ZMod 4) :
    i^x.val = if x.val = 0 then 1 else if x.val = 1 then i else
      if x.val = 2 then -1 else -i := by
  have h := ZMod.val_lt x
  rcases (show x.val=0 ∨ x.val=1 ∨ x.val=2 ∨ x.val=3 by omega) with h|h|h|h <;>
    rw [h] <;> norm_num [hi,show i^3 = -i by rw [pow_succ,hi,neg_mul,one_mul]]

theorem short_P_one (hp : 5 < p) (hi : i^2 = -1) (hζ : ∀ n : ℕ, ζ^n = i^(rho p n).val) :
    pt p (op (1:K) seed) 1 = 0 := by
  have h := word1 hi hζ 1 0 0
  simp only [sum_range_succ,sum_range_zero,zero_add,block_one,pow_zero] at h
  simp +decide only [small_phase hi,↓reduceIte,single_1_0 hp,single_1_2 hp,single_1_3 hp,
    map_mul,map_neg,map_one,map_ofNat] at h
  rw [h]
  ring

theorem short_P_zeta (hp : 5 < p) (hi : i^2 = -1) (hζ : ∀ n : ℕ, ζ^n = i^(rho p n).val) :
    pt p (op ζ seed) 1 = (-2 + 2*i) * algebraMap (ZMod p) K (H1 p 1 1) := by
  have h := word1 hi hζ 1 1 0
  simp only [sum_range_succ,sum_range_zero,zero_add,block_one,pow_zero,pow_one] at h
  simp +decide only [small_phase hi,↓reduceIte,single_1_0 hp,single_1_2 hp,single_1_3 hp,
    map_mul,map_neg,map_one,map_ofNat] at h
  rw [h]
  ring

omit [Algebra (ZMod p) K] in
private theorem root_square (hp : 5 < p) (hi : i^2 = -1)
    (hζ : ∀ n : ℕ, ζ^n = i^(rho p n).val) : ζ^2 = -1 := by
  obtain ⟨y,hy,_,h⟩ := roots hp i hi
  rw [← pow_one ζ,hζ,← h,pow_one,hy]

private theorem short_jj (p : ℕ) (z : K) :
    pt p (jj seed) z = pt p (op 1 seed) z - pt p (op (-1) seed) z := by
  simp only [pt,jj,Pi.sub_apply,sub_mul,sum_sub_distrib]

theorem short_J_one (hp : 5 < p) (hi : i^2 = -1) (hζ : ∀ n : ℕ, ζ^n = i^(rho p n).val) :
    pt p (jj (seed : ℕ → K)) 1 = 8 * algebraMap (ZMod p) K (H1 p 1 1) := by
  have h := word1 hi hζ 1 2 0
  simp only [sum_range_succ,sum_range_zero,zero_add,block_one,pow_zero,root_square hp hi hζ] at h
  simp +decide only [small_phase hi,↓reduceIte,single_1_0 hp,single_1_2 hp,single_1_3 hp,
    map_mul,map_neg,map_one,map_ofNat] at h
  rw [short_jj,short_P_one hp hi hζ,h]
  ring

theorem short_J_zeta (hp : 5 < p) (hi : i^2 = -1) (hζ : ∀ n : ℕ, ζ^n = i^(rho p n).val) :
    pt p (jj seed) ζ = -4*i * algebraMap (ZMod p) K (H1 p 1 1) := by
  have h := word1 hi hζ 1 0 1
  have h' := word1 hi hζ 1 2 1
  simp only [sum_range_succ,sum_range_zero,zero_add,block_one,pow_zero,pow_one,
    root_square hp hi hζ] at h h'
  simp +decide only [small_phase hi,↓reduceIte,single_1_0 hp,single_1_2 hp,single_1_3 hp,
    map_mul,map_neg,map_one,map_ofNat] at h h'
  rw [short_jj,h,h']
  ring

set_option maxHeartbeats 1800000 in
theorem short_b_one (hp : 5 < p) (hi : i^2 = -1) (hζ : ∀ n : ℕ, ζ^n = i^(rho p n).val) :
    pt p (op (1:K) (op 1 seed)) 1 + pt p (op (1:K) (op 1 seed)) (-1) =
      16 * (algebraMap (ZMod p) K (H1 p 1 1))^2 := by
  have h := word2 hi hζ 1 1 0 0 0
  have h' := word2 hi hζ 1 1 0 0 2
  simp only [sum_range_succ,sum_range_zero,zero_add,block_one,pow_zero,
    root_square hp hi hζ] at h h'
  simp +decide only [small_phase hi,↓reduceIte] at h h'
  have h₁ := congrArg (algebraMap (ZMod p) K) (factor_one hp)
  simp only [map_add,map_mul,map_ofNat,map_pow] at h₁
  rw [h,h']
  linear_combination 2 * h₁

set_option maxHeartbeats 1800000 in
theorem short_b_zeta (hp : 5 < p) (hi : i^2 = -1) (hζ : ∀ n : ℕ, ζ^n = i^(rho p n).val) :
    pt p (op 1 (op ζ seed)) 1 + pt p (op 1 (op ζ seed)) (-1) =
      12 * (algebraMap (ZMod p) K (H1 p 1 1))^2 +
        2*(1+i)*algebraMap (ZMod p) K (B p) := by
  have h := word2 hi hζ 1 1 1 0 0
  have h' := word2 hi hζ 1 1 1 0 2
  simp only [sum_range_succ,sum_range_zero,zero_add,block_one,pow_zero,pow_one,
    root_square hp hi hζ] at h h'
  simp +decide only [small_phase hi,↓reduceIte] at h h'
  have h₁ := congrArg (algebraMap (ZMod p) K) (factor_real hp)
  have h₂ := congrArg (algebraMap (ZMod p) K) (factor_im hp)
  simp only [map_add,map_sub,map_mul,map_ofNat,map_pow] at h₁ h₂
  rw [h,h']
  linear_combination 2 * h₁ + 2*i*h₂

end Four.WeightFour
end
