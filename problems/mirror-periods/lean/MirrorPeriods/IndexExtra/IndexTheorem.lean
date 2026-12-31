module

public import MirrorPeriods.IndexExtra.Table
public import MirrorPeriods.IndexExtra.Quantitative
public import MirrorPeriods.IndexExtra.Lattice
public import MirrorPeriods.IndexExtra.KrullDimension

/-!
# Order and growth for the reflexive index on the complex orbit quotient
-/

@[expose] public section
namespace MirrorPeriods.Index

open Filter Asymptotics Real
open scoped Topology

variable {n : ℕ}

theorem faithful_iff (hn : 2 ≤ n) :
    Function.Injective (restrictedChi n) ↔ defect n = 1 := by
  rw [← MonoidHom.ker_eq_bot_iff, ← Subgroup.card_eq_one,restricted_kernel hn]

theorem reflexive_character (hn : 2 ≤ n) :
    reflexiveIndex n = Nat.card (restrictedChi n).range := by
  rw [← Int.ofNat_inj,reflexive_index hn,restricted_image hn]

theorem reflexive_product (hn : 2 ≤ n) :
    (reflexiveIndex n : ℤ) * defect n = mPrime n := by
  rw [reflexive_index hn,index_mul]

theorem reflexive_faithful (hn : 2 ≤ n) :
    (reflexiveIndex n : ℤ) = mPrime n ↔ Function.Injective (restrictedChi n) := by
  rw [faithful_iff hn,← reflexive_product hn,reflexive_index hn]
  constructor
  · intro h
    exact Int.ofNat_inj.mp (mul_left_cancel₀ (index_pos hn).ne'
      (h.symm.trans (mul_one _).symm))
  · intro h
    simp [h]

theorem reflexive_real (hn : 2 ≤ n) :
    (reflexiveIndex n : ℝ) = (index n : ℝ) := by
  exact_mod_cast reflexive_index hn

theorem even_failure :
    ¬ ∀ n : ℕ, 2 ≤ n → Even n → (reflexiveIndex n : ℤ) = mPrime n :=
  fun h => table_254.strict.ne (h _ (by decide) ⟨127,rfl⟩)

theorem reflexive_growth (hn : 2 ≤ n) :
    (mPrime n:ℝ)^((5:ℝ)/8) / (constant n:ℝ) ≤ (reflexiveIndex n:ℝ) := by
  rw [reflexive_real hn]; exact growth_real hn

theorem reflexive_log_limit :
    Tendsto (fun n : ℕ => log (reflexiveIndex n:ℝ) / log ((syl n:ℝ)-1)) atTop (𝓝 2) := by
  refine index_log_limit.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  simp only [reflexive_real hn]

theorem reflexive_lower {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ((syl n:ℝ)-1)^(2-ε) < (reflexiveIndex n:ℝ) := by
  filter_upwards [eventually_ge_atTop 2,
    reflexive_log_limit.eventually (lt_mem_nhds (sub_lt_self (2:ℝ) hε)),
    base_tends.eventually (eventually_gt_atTop 0)] with n hn he hb
  have h₁ : (0:ℝ) < (syl n:ℝ)-1 := by
    exact_mod_cast (show 0 < base n from base_one n)
  have h₂ : (0:ℝ) < reflexiveIndex n := by
    rw [reflexive_real hn]
    exact_mod_cast index_pos hn
  simp only [base,Int.cast_sub,Int.cast_one] at hb
  rw [← log_lt_log_iff (rpow_pos_of_pos h₁ _) h₂,log_rpow h₁]
  exact (lt_div_iff₀ hb).mp he

/-- All parts of the index theorem for the specified complex quotient.
The index uses sheaf isomorphisms on the whole orbit space and the
double dual of the tensor power of its canonical line on the free locus. -/
theorem index_theorem :
    (∀ n : ℕ, 2 ≤ n →
      (reflexiveIndex n:ℤ) = mPrime n / (Int.gcd (mPrime n) (E n) : ℤ) ∧
      reflexiveIndex n = Nat.card (restrictedChi n).range ∧
      Nat.card (restrictedChi n).ker = defect n ∧
      (mPrime n:ℝ)^((5:ℝ)/8) / (constant n:ℝ) ≤ (reflexiveIndex n:ℝ)) ∧
    53 ∣ defect 159 ∧ 499 ∣ defect 254 ∧ 151 ∣ defect 764 ∧ 523 ∣ defect 892 ∧
    ((fun n : ℕ => log (defect n:ℝ)) =O[atTop]
      (fun n => (log (mPrime n:ℝ))^((7:ℝ)/8))) ∧
    Tendsto (fun n : ℕ => log (reflexiveIndex n:ℝ) / log ((syl n:ℝ)-1)) atTop (𝓝 2) :=
  ⟨fun _ hn => ⟨reflexive_index hn,reflexive_character hn,restricted_kernel hn,reflexive_growth hn⟩,
    table_159.divisor,table_254.divisor,table_764.divisor,table_892.divisor,
    seven_eighths,reflexive_log_limit⟩

end MirrorPeriods.Index
