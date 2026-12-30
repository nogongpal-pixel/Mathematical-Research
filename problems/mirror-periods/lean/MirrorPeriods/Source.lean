module

public import MirrorPeriods.Polytope

/-!
# Original factorial formulas on the integer relation lattice

The functions on integer vectors below are used on the cone `inCone`.
All nondistinguished entries and all row totals there are nonnegative.
The sign in the exceptional row is (-1)^(m-1) when the entry is -m < 0,
equal to (-1)^(m+1). Every factorial argument is a natural number.
-/

@[expose] public section
noncomputable section
open MvPowerSeries Finset
open scoped Classical
namespace MirrorPeriods.Rows
open MirrorPeriods.Lattice Variables Harmonic

variable {α β ι : Type}

def total (T : Finset α) (m : α → ℤ) : ℕ := (∑ i ∈ T, m i).toNat

def fac (T : Finset α) (m : α → ℤ) : ℚ := ∏ i ∈ T, ((m i).toNat.factorial : ℚ)

def multinomial (T : Finset α) (m : α → ℤ) : ℚ :=
  ((total T m).factorial : ℚ) / fac T m

variable [Fintype α] [DecidableEq α] [DecidableEq β]

def correction (ρ : α → β) (j : α) (m : α → ℤ) : ℚ :=
  (-1:ℚ)^((-m j).toNat - 1) * (total (row ρ (ρ j)) m).factorial *
    ((-m j).toNat - 1).factorial / fac (peers ρ j) m

def markedPeriod (ρ : α → β) (j : α) (m : α → ℤ) : ℚ :=
  if 0 ≤ m j then multinomial (row ρ (ρ j)) m else 0

def markedNumerator (ρ : α → β) (j : α) (m : α → ℤ) : ℚ :=
  if 0 ≤ m j then
    multinomial (row ρ (ρ j)) m *
      (harmonic (total (row ρ (ρ j)) m) - harmonic (m j).toNat)
  else correction ρ j m

theorem other_total (c : Chart) (ρ : α → β) {j : α} (k : Exp α)
    {T : Finset α} (h : j ∉ T) : total T (decode c ρ j k) = count T k := by
  rw [total, sum_congr (rfl : T = T) (fun i hi =>
    decode_other c ρ (show i ≠ j from fun e => h (e ▸ hi)) k),
    ← Nat.cast_sum, Int.toNat_natCast, count]

theorem other_fac (c : Chart) (ρ : α → β) {j : α} (k : Exp α)
    {T : Finset α} (h : j ∉ T) :
    fac T (decode c ρ j k) = ∏ x ∈ T, ((k x).factorial : ℚ) := by
  refine prod_congr (rfl : T = T) fun i hi => ?_
  rw [decode_other c ρ (show i ≠ j from fun e => h (e ▸ hi)), Int.toNat_natCast]

theorem other_multi (c : Chart) (ρ : α → β) {j : α} (k : Exp α)
    {T : Finset α} (h : j ∉ T) : multinomial T (decode c ρ j k) = multi T k := by
  rw [multinomial, other_fac _ _ _ h, other_total _ _ _ h, multi_eq]

theorem total_naive (ρ : α → β) (j : α) (k : Exp α) :
    total (row ρ (ρ j)) (decode .naive ρ j k) = k j + count (peers ρ j) k := by
  rw [total, ← full_row ρ j, sum_insert (self_not_mem ρ j), decode_naive]
  simp only [asInt, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ← Nat.cast_sum, ← Nat.cast_add,
    Int.toNat_natCast, count]

theorem total_true (ρ : α → β) (j : α) (k : Exp α) :
    total (row ρ (ρ j)) (decode .trueMap ρ j k) = k j := by
  rw [total, true_total, Int.toNat_natCast]

theorem ordinary_split (c : Chart) (ρ : α → β) (j : α) (k : Exp α)
    (h : 0 ≤ decode c ρ j k j) :
    let m := decode c ρ j k
    total (row ρ (ρ j)) m = (m j).toNat + count (peers ρ j) k ∧
    c.ordinary (k j) (count (peers ρ j) k) = comb (m j).toNat (count (peers ρ j) k) ∧
    c.inserted (k j) (count (peers ρ j) k) =
      comb (m j).toNat (count (peers ρ j) k) *
        (harmonic (total (row ρ (ρ j)) m) - harmonic (m j).toNat) := by
  cases c with
  | naive =>
    simp only [total_naive, Chart.ordinary, Chart.inserted]
    simp [decode_naive, asInt]
  | trueMap =>
    have he : count (peers ρ j) k ≤ k j := by simpa [decode_true, sub_nonneg] using h
    simp [total_true, decode_true, Chart.ordinary, Chart.inserted, he, Nat.sub_add_cancel he]

theorem ordinary_fac (c : Chart) (ρ : α → β) (j : α) (k : Exp α)
    (h : 0 ≤ decode c ρ j k j) :
    multinomial (row ρ (ρ j)) (decode c ρ j k) =
      multi (peers ρ j) k * c.ordinary (k j) (count (peers ρ j) k) := by
  have hs := ordinary_split c ρ j k h
  rw [multinomial, hs.1, hs.2.1, ← full_row ρ j, multi_eq, comb, fac, prod_insert (self_not_mem ρ j),
    ← other_fac c ρ k (self_not_mem ρ j), fac]
  field_simp

theorem exceptional_fac (ρ : α → β) (j : α) (k : Exp α)
    (h : k j < count (peers ρ j) k) :
    correction ρ j (decode .trueMap ρ j k) =
      multi (peers ρ j) k * tail (k j) (count (peers ρ j) k - k j - 1) := by
  rw [correction, decode_true, total_true, other_fac _ _ _ (self_not_mem ρ j), multi_eq, tail]
  rw [show (-((k j:ℤ) - (count (peers ρ j) k:ℤ))).toNat = count (peers ρ j) k - k j by omega,
    show k j + (count (peers ρ j) k - k j - 1) + 1 = count (peers ρ j) k by omega]
  field_simp

theorem marked (c : Chart) (ρ : α → β) (j : α) (k : Exp α) :
    markedPeriod ρ j (decode c ρ j k) = value j (peers ρ j) c.ordinary k ∧
    markedNumerator ρ j (decode c ρ j k) = value j (peers ρ j) c.inserted k := by
  by_cases h : 0 ≤ decode c ρ j k j
  · simp only [markedPeriod, markedNumerator, ite_eq_left h, value, ordinary_fac c ρ j k h,
      (ordinary_split c ρ j k h).2.1, (ordinary_split c ρ j k h).2.2, mul_assoc, and_self]
  cases c with
  | naive => simp [decode_naive, asInt] at h
  | trueMap =>
    have hlt : k j < count (peers ρ j) k := by simpa [decode_true, sub_nonneg] using h
    simp only [markedPeriod, markedNumerator, value, Chart.ordinary, Chart.inserted, ite_eq_right h,
      ite_eq_right (not_le.mpr hlt), mul_zero, exceptional_fac ρ j k hlt, and_self]

variable [Fintype β]

/-- All rows apart from the distinguished one. -/
def remaining (ρ : α → β) (j : α) (m : α → ℤ) : ℚ :=
  ∏ i ∈ others ρ j, multinomial (row ρ i) m

theorem remaining_eq (c : Chart) (ρ : α → β) (j : α) (k : Exp α) :
    remaining ρ j (decode c ρ j k) = ∏ i ∈ others ρ j, multi (row ρ i) k :=
  prod_congr rfl fun _ hi => other_multi c ρ k
    (fun he => mem_others.mp hi (mem_row.mp he).symm)

/-- The period φ₀, extended by zero and written in the chart c. -/
def period (c : Chart) (v : α → ι → ℤ) (ρ : α → β) (j : α) : QRing α :=
  fun k =>
    let m := decode c ρ j k
    if relation v m = 0 then markedPeriod ρ j m * remaining ρ j m else 0

/-- The numerator φᵢⱼ (naive), or φᵢⱼ + τᵢⱼ (true). -/
def numerator (c : Chart) (v : α → ι → ℤ) (ρ : α → β) (j : α) : QRing α :=
  fun k =>
    let m := decode c ρ j k
    if relation v m = 0 then markedNumerator ρ j m * remaining ρ j m else 0

theorem period_eq (c : Chart) (v : α → ι → ℤ) (ρ : α → β) (j : α) :
    period c v ρ j = part (weight c v ρ j) 0 (unprojected c ρ j) := by
  refine MvPowerSeries.ext fun k => ?_
  rw [coeff_part, coeff_unprojected, coeff_apply, period,
    (marked c ρ j k).1, remaining_eq, weight, AddMonoidHom.comp_apply, raw]

theorem numerator_eq (c : Chart) (v : α → ι → ℤ) (ρ : α → β) (j : α) :
    numerator c v ρ j =
      part (weight c v ρ j) 0 (unprojected c ρ j * sub (peers ρ j) (signedLog c.sign)) := by
  refine MvPowerSeries.ext fun k => ?_
  rw [coeff_part, coeff_numerator, coeff_apply, numerator,
    (marked c ρ j k).2, remaining_eq, weight, AddMonoidHom.comp_apply, raw]

end MirrorPeriods.Rows
