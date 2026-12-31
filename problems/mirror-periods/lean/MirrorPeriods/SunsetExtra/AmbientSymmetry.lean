module

public import MirrorPeriods.SunsetExtra.Ambient
public import Mathlib.Logic.Equiv.Fintype

/-!
# Square-free symmetrization and the explicit linear correction
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open Finset PowerSeries Filter
open scoped Topology


variable {n m j : ℕ}

theorem permute_kernel (σ : Equiv.Perm (Fin n)) (m : ℕ) (d : Fin n → ℕ) :
    kernel m (d ∘ σ) = kernel m d := by
  have he : Nat.multinomial univ (d ∘ σ) = Nat.multinomial univ d := by
    simp only [Nat.multinomial, Function.comp_apply]
    rw [Equiv.sum_comp σ d, Equiv.prod_comp σ (fun i => (d i).factorial)]
  rw [kernel, kernel, he]

theorem permute_diagonal (σ : Equiv.Perm (Fin n)) {d : Fin n → ℕ}
    (hd : d ∈ univ.piAntidiag m) : (d ∘ σ) ∈ univ.piAntidiag m := by
  exact mem_piAntidiag.mpr ⟨(Equiv.sum_comp σ d).trans (mem_piAntidiag.mp hd).1,
    fun _ _ => mem_univ _⟩

def subsetMoment (m : ℕ) (s : Finset (Fin n)) :=
  ∑ d ∈ (univ : Finset (Fin n)).piAntidiag m, kernel m d * ∏ i ∈ s, hNumber (d i)

theorem subsetMoment_permute (σ : Equiv.Perm (Fin n)) (m : ℕ) (s : Finset (Fin n)) :
    subsetMoment m (s.map σ.toEmbedding) = subsetMoment m s := by
  refine sum_bij' (fun d _ => d ∘ σ) (fun d _ => d ∘ σ.symm)
    (fun _ h => permute_diagonal _ h) (fun _ h => permute_diagonal _ h) ?_ ?_ ?_
  · intro d _; ext i; simp
  · intro d _; ext i; simp
  intro d _
  rw [prod_map, permute_kernel]; rfl

theorem prefix_card (hj : j ≤ n) :
    (univ.filter (fun i : Fin n => i.val < j)).card = j := by
  rcases hj.eq_or_lt with rfl | h
  · simp
  have he : univ.filter (fun i : Fin n => i.val < j) = Iio (⟨j,h⟩ : Fin n) := by
    ext i
    simp [Fin.lt_def]
  rw [he, Fin.card_Iio]

theorem subsetMoment_eq (m : ℕ) {s : Finset (Fin n)} (hs : s.card = j) :
    subsetMoment m s = weightedMoment n m j := by
  have hj : j ≤ n := by simpa [hs] using s.card_le_univ
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq _ s ((prefix_card hj).trans hs.symm)
  rw [← hσ, subsetMoment_permute]
  simp only [subsetMoment, weightedMoment, prod_filter, hWord]

def symmetricH (j : ℕ) (d : Fin n → ℕ) : ℝ :=
  ∑ s ∈ powersetCard j (univ : Finset (Fin n)), ∏ i ∈ s, hNumber (d i)

theorem weightedMoment_symmetry (n m j : ℕ) :
    (n.choose j : ℝ) * weightedMoment n m j =
      ∑ d ∈ (univ : Finset (Fin n)).piAntidiag m, kernel m d * symmetricH j d := by
  simp only [symmetricH, mul_sum]
  rw [sum_comm]
  have h (s : Finset (Fin n)) (hs : s ∈ powersetCard j univ) :=
    subsetMoment_eq m (mem_powersetCard.mp hs).2
  rw [show (∑ s ∈ powersetCard j (univ : Finset (Fin n)),
      ∑ d ∈ (univ : Finset (Fin n)).piAntidiag m, kernel m d * ∏ i ∈ s, hNumber (d i)) =
      ∑ _s ∈ powersetCard j (univ : Finset (Fin n)), weightedMoment n m j from sum_congr rfl h]
  simp [card_powersetCard]

theorem weightedMoment_eq (hj : j ≤ n) (m : ℕ) :
    weightedMoment n m j = (∑ d ∈ (univ : Finset (Fin n)).piAntidiag m,
      kernel m d * symmetricH j d) / (n.choose j : ℝ) := by
  have hp : 0 < (n.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hj
  rw [← weightedMoment_symmetry, mul_div_cancel_left₀ _ hp.ne']

theorem symmetricH_one (d : Fin n → ℕ) : symmetricH 1 d = ∑ i, hNumber (d i) := by
  simp [symmetricH, powersetCard_one, sum_map]

theorem ambientCoeff_one (hn : 0 < n) (m : ℕ) :
    ambientCoeff n m 1 = 2 * hNumber m * moment n m -
      (2 / (n:ℝ)) * ∑ d ∈ (univ : Finset (Fin n)).piAntidiag m,
        kernel m d * ∑ i, hNumber (d i) := by
  rw [ambientCoeff_linear hn, weightedMoment_eq hn]
  simp only [symmetricH_one, Nat.choose_one_right]
  ring

/-- In the invariant square-free ring, h^i gives i! times the elementary
symmetric monomial, and every subset gives the same weighted sum. -/
theorem ambientCoeff_symmetric (hj : j ≤ n) (m : ℕ) :
    ambientCoeff n m j =
      ∑ i ∈ range (j+1), coeff i ((rising m)^2) *
        (besselFactor (j-i) * ((∑ d ∈ (univ : Finset (Fin n)).piAntidiag m,
          kernel m d * symmetricH (j-i) d) / (n.choose (j-i) : ℝ))) := by
  rw [ambientCoeff, ambientSeries, ps_coeff_mul]
  refine sum_congr rfl fun i _ => ?_
  have hi : j-i ≤ n := (Nat.sub_le j i).trans hj
  rw [harmonicBlock_coeff hi, weightedMoment_eq hi]

end MirrorPeriods.Sunset