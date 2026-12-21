import PPResidues

/-! Reduction of a finite rational sum to its central term modulo p. The
witness lives in ZMod (p^4), the same ring as the final conjecture. -/
namespace Four.Tower.PrimePower
open Four.Tower Finset
variable {p : ℕ} [hp : Fact p.Prime]

theorem reduce_sum {s : Finset ℕ} {f : ℕ → ℚ} {v : ℕ → R p}
    (hv : ∀ i ∈ s, Reduced p (f i) (v i)) : Reduced p (∑ i ∈ s, f i) (∑ i ∈ s, v i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,1,hp.out.not_dvd_one,by simp,by simp⟩
  | @insert a t ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact Reduced.add hp.out (hv a (mem_insert_self ..)) (ih (fun _ h => hv _ (mem_insert_of_mem h)))

/-- For a row of integral rational ratios, positive valuation off the
center gives the leading digit of the entire normalized sum. -/
theorem leading_digit (f : ℕ → ℚ) (n m : ℕ) (hm : m < n) (D : ℚ)
    (hc : f m ≠ 0) {u : R p} (center : Reduced p (f m / D) u)
    (off : ∀ i < n, i ≠ m → f i ≠ 0 ∧ 1 ≤ padicValRat p (f i / f m)) :
    ∃ e : R p, Reduced p ((∑ i ∈ range n, f i) / D) (u + (p:R p)*e) := by
  classical
  let S := (range n).erase m
  let a (i : ℕ) := rationalResidue p (f i / f m)
  have hmem : m ∈ range n := mem_range.mpr hm
  have small (i) (hi : i ∈ S) : (p:R p) ∣ a i := by
    obtain ⟨h₁,h₂⟩ := mem_erase.mp hi
    obtain ⟨hn,hv⟩ := off i (mem_range.mp h₂) h₁
    simpa [a] using reduce_order (k:=1) (div_ne_zero hn hc) hv
  have hsum : (p:R p) ∣ ∑ i ∈ S, a i := Finset.dvd_sum small
  obtain ⟨e,he⟩ := hsum
  refine ⟨u*e,?_⟩
  have red : Reduced p (∑ i ∈ S, f i / f m) (∑ i ∈ S, a i) := by
    apply reduce_sum
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_erase.mp hi
    exact reduce_nonneg (le_trans (by decide : (0:ℤ) ≤ 1) (off i (mem_range.mp h₂) h₁).2)
  have r := Reduced.add hp.out center (reduced_mul center red)
  convert r using 1
  · rw [← add_sum_erase _ _ hmem]
    dsimp only [S]
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    field_simp
  · rw [he]
    ring

end Four.Tower.PrimePower
