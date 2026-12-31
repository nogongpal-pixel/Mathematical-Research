module

public import MirrorPeriods.Walk.Paths

/-!
# Height slices and the binomial expression for the return probability
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Walk

variable {n : ℕ} {z : Z}

theorem only_height (b : Bits n) (r k : ℕ) (h : z 2 ≠ (r:ℤ)-k) :
    (layer b 1 ^ r * layer b (-1) ^ k).coeff z = 0 := by
  by_contra he
  have ht := (((layer_height b 1).pow r).mul ((layer_height b (-1)).pow k)) z he
  exact h (by simpa [sub_eq_add_neg] using ht)

theorem slice_expansion (b : Bits n) (k : ℕ) (z : Z) :
    (law b ^ k).coeff z = mass n ^ k *
      ∑ r ∈ range (k+1), (k.choose r : ℚ) *
        (layer b 1 ^ r * layer b (-1) ^ (k-r)).coeff z := by
  simp only [law_layers, smul_pow, add_pow, ← nsmul_eq_mul', AddMonoidAlgebra.coeff_smul,
    AddMonoidAlgebra.coeff_sum, Finsupp.smul_apply, Finsupp.finsetSum_apply,
    smul_eq_mul]
  simp only [nsmul_eq_mul]

theorem odd_slice (b : Bits n) (s : ℕ) (hz : z 2 = 0) :
    (law b ^ (2*s+1)).coeff z = 0 := by
  rw [slice_expansion]
  apply mul_eq_zero_of_right
  refine sum_eq_zero fun i hi => ?_
  rw [mem_range] at hi
  rw [only_height b _ _ (by omega),mul_zero]

theorem even_slice (b : Bits n) (s : ℕ) (hz : z 2 = 0) :
    (law b ^ (2*s)).coeff z = mass n ^ (2*s) * ((2*s).choose s *
      ((∏ i : Digits n, digit (2^i.val) * digit (-(2^i.val))) ^ s).coeff z) := by
  rw [slice_expansion]
  rw [sum_eq_single_of_mem s (mem_range.mpr (by omega))]
  · rw [show 2*s-s = s by omega,← mul_pow, pair_product]
  intro i hi hn
  rw [mem_range] at hi
  rw [only_height b _ _ (by omega),mul_zero]

theorem same_horizontal_slice (b c : Bits n) (k : ℕ) (hz : z 2 = 0) :
    probability (W b) k z = probability (W c) k z := by
  simp only [paths,W,← map_pow,coeff_embed]
  obtain ⟨s, hs⟩ : ∃ s, k = 2*s ∨ k = 2*s+1 := ⟨k/2,by omega⟩
  rcases hs with rfl|rfl
  · rw [even_slice b s hz,even_slice c s hz]
  rw [odd_slice b s hz,odd_slice c s hz]

theorem parity (b : Bits n) (m : ℕ) {z : Z}
    (hp : 0 < probability (W b) m z) : z 2 % 2 = m % (2:ℤ) := by
  simp only [paths,W,← map_pow,coeff_embed] at hp
  have hh : (law b ^ m).coeff z ≠ 0 := by
    exact (Rat.cast_pos.mp hp).ne'
  rw [slice_expansion] at hh
  obtain ⟨i,hi,ha⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hh)
  rw [mem_range] at hi
  by_contra he
  exact ha (by rw [only_height b _ _ (by omega),mul_zero])

theorem odd_return (b : Bits n) (s : ℕ) : probability (W b) (2*s+1) 0 = 0 := by
  simp only [paths,W,← map_pow,coeff_embed,odd_slice b s (show (0 : Z) 2 = 0 from rfl),
    Rat.cast_zero]

end MirrorPeriods.Walk
