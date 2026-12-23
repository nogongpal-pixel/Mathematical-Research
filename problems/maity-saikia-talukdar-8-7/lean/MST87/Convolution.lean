import MST87.SevenNorm

namespace MST87
open PowerSeries Finset
noncomputable section
namespace Seven
def slot (i j : ℕ) := if j ≤ i then i-j else i+7-j

lemma slice_mul (i j : ℕ) (hi : i<7) (hj : j<7) (a b : PS) :
    proj i (proj j a * b) = proj j a * proj (slot i j) b := by
  ext n
  rw [coeff_proj,coeff_mul,coeff_mul]
  by_cases e : n%7=i
  · rw [if_pos e]
    refine sum_congr rfl (fun p hp => ?_)
    rw [mem_antidiagonal] at hp
    by_cases f : p.1%7=j
    · rw [coeff_proj p.2,if_pos (by unfold slot; split <;> omega)]
    · rw [mono_proj j a _ f,zero_mul,zero_mul]
  · rw [if_neg e, ← coeff_mul]
    exact ((mono_proj j a).mul (mono_proj (slot i j) b) n (by unfold slot; split <;> omega)).symm

lemma sum_seven (a : PS) : a = proj 0 a + proj 1 a + proj 2 a + proj 3 a +
    proj 4 a + proj 5 a + proj 6 a := by
  ext n
  rcases (show n%7=0 ∨ n%7=1 ∨ n%7=2 ∨ n%7=3 ∨ n%7=4 ∨ n%7=5 ∨ n%7=6 by omega) with
    h|h|h|h|h|h|h <;> simp [h]

def slotMul (a b : PS) (i j : ℕ) : PS := proj j a * proj (slot i j) b

theorem proj_mul (i : ℕ) (hi : i<7) (a b : PS) :
    proj i (a*b) = slotMul a b i 0 + slotMul a b i 1 + slotMul a b i 2 +
      slotMul a b i 3 + slotMul a b i 4 + slotMul a b i 5 + slotMul a b i 6 := by
  nth_rw 1 [sum_seven a]
  simp only [add_mul,proj_add,slotMul,slice_mul i 0 hi (by decide),
    slice_mul i 1 hi (by decide),
    slice_mul i 2 hi (by decide),
    slice_mul i 3 hi (by decide),
    slice_mul i 4 hi (by decide),
    slice_mul i 5 hi (by decide),
    slice_mul i 6 hi (by decide)]

end Seven

end
end MST87
