module

public import MirrorPeriods.Absolute.Component
public import MirrorPeriods.Counterexample

/-!
# Global factorial arrays on the two relation monoids
-/

@[expose] public section
noncomputable section
open MvPowerSeries Finset
open scoped Classical
namespace MirrorPeriods.Rows


open MirrorPeriods.Lattice Variables AS

variable {α β ι : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
variable {v : α → ι → ℤ} {ρ : α → β} {j : α}

def factorials (ρ : α → β) (m : α → ℤ) : ℚ :=
  ∏ i, ((total (row ρ i) m).factorial : ℚ)

def phiZero (v : α → ι → ℤ) (ρ : α → β) (m : α → ℤ) : ℚ :=
  if relation v m = 0 ∧ ∀ x, 0 ≤ m x then factorials ρ m / fac univ m else 0

def phi (v : α → ι → ℤ) (ρ : α → β) (j : α) (m : α → ℤ) : ℚ :=
  phiZero v ρ m * (harmonic (total (row ρ (ρ j)) m) - harmonic (m j).toNat)

def tau (v : α → ι → ℤ) (ρ : α → β) (j : α) (m : α → ℤ) : ℚ :=
  if relation v m = 0 ∧ m j < 0 ∧ inCone .trueMap ρ j m then
    let r := (-m j).toNat
    (-1:ℚ)^(r+1) * (r-1).factorial * factorials ρ m / fac (univ.erase j) m
  else 0

omit [DecidableEq α] in
theorem product_rows (ρ : α → β) (j : α) (m : α → ℤ) :
    multinomial (row ρ (ρ j)) m * remaining ρ j m = factorials ρ m / fac univ m := by
  rw [remaining,others,mul_prod_erase univ (fun i => multinomial (row ρ i) m) (mem_univ (ρ j))]
  simp only [multinomial,factorials,prod_div_distrib,fac,row,prod_fiberwise]

theorem correction_product {m : α → ℤ} (ρ : α → β) (j : α) (hn : m j < 0) :
    correction ρ j m * remaining ρ j m =
      (-1:ℚ)^((-m j).toNat+1) * ((-m j).toNat-1).factorial * factorials ρ m /
        fac (univ.erase j) m := by
  have he (T : Finset α) (hj : j ∈ T) : fac (T.erase j) m = fac T m := by
    rw [fac,fac,← mul_prod_erase T _ hj]
    simp [Int.toNat_of_nonpos hn.le]
  have hs : (-1:ℚ)^((-m j).toNat+1) = (-1:ℚ)^((-m j).toNat-1) := by
    rw [show (-m j).toNat+1 = (-m j).toNat-1+2 by omega,pow_add]
    ring
  rw [correction,peers,he _ (by simp),he _ (mem_univ j),hs,
    mul_div_assoc _ (factorials ρ m),← product_rows ρ j]
  unfold multinomial
  ring

theorem original_period (c : Chart) (v : α → ι → ℤ) (ρ : α → β) (j : α) :
    restore c ρ j (period c v ρ j) = phiZero v ρ := by
  suffices h : restore .naive ρ j (period .naive v ρ j) = phiZero v ρ by
    cases c
    exacts [h,(restore_period _ _ _).trans h]
  funext m
  by_cases hn : ∀ x, 0 ≤ m x
  · have h : inCone .naive ρ j m := hn
    simp only [restore,ite_eq_left h,coeff_apply,period,decode_encode _ _ _ h,
      markedPeriod,product_rows,phiZero,hn,and_true,implies_true,ite_true]
  simp [restore,inCone,phiZero,hn]

theorem ordinary_value (c : Chart) (v : α → ι → ℤ) (ρ : α → β) (j : α)
    {m : α → ℤ} (hn : ∀ x, 0 ≤ m x) :
    restore c ρ j (numerator c v ρ j) m = phi v ρ j m := by
  have h : inCone c ρ j m := by
    cases c
    exacts [hn,⟨fun x _ => hn x,sum_nonneg fun x _ => hn x⟩]
  simp only [restore,ite_eq_left h,coeff_apply,numerator,decode_encode _ _ _ h,
    markedNumerator,phi,phiZero,hn,and_true,implies_true,ite_true,ite_mul,zero_mul]
  rw [mul_right_comm,product_rows]

theorem phi_numerator (v : α → ι → ℤ) (ρ : α → β) (j : α) :
    restore .naive ρ j (numerator .naive v ρ j) = phi v ρ j := by
  funext m
  by_cases h : ∀ x, 0 ≤ m x
  · exact ordinary_value _ _ _ _ h
  simp [restore,inCone,h,phi,phiZero]

theorem tau_numerator (v : α → ι → ℤ) (ρ : α → β) (j : α) :
    restore .trueMap ρ j (numerator .trueMap v ρ j) = phi v ρ j + tau v ρ j := by
  funext m
  rw [Pi.add_apply]
  by_cases h : ∀ x, 0 ≤ m x
  · rw [ordinary_value _ _ _ _ h]
    simp [tau,not_lt.mpr (h j)]
  have he : phi v ρ j m = 0 := by simp [phi,phiZero,h]
  rw [he,zero_add,restore,tau]
  by_cases ht : inCone .trueMap ρ j m
  · have hn : m j < 0 := lt_of_not_ge fun h' => h fun i =>
      if hi : i = j then hi ▸ h' else ht.1 i hi
    simp only [ht,hn,and_self,and_true,ite_true,coeff_apply,numerator,
      decode_encode _ _ _ ht,markedNumerator,ite_eq_right hn.not_ge,correction_product _ _ hn]
  simp [ht]

theorem one_row_log [Subsingleton β] (v : α → ι → ℤ) (ρ : α → β) (j : α) :
    Nonnegative (logMirror .naive v ρ j) :=
  log_nonnegative (omission_single v ρ j) j

end MirrorPeriods.Rows
