module

public import MirrorPeriods.Variables

/-!
# A distinguished row in either coordinate chart

Extract the power of the distinguished variable first. The remaining row is
then an ordinary univariate substitution. This separation also handles rows
of size one and labels whose vectors coincide.
-/

@[expose] public section
noncomputable section
open MvPowerSeries Finset
namespace MirrorPeriods.Variables
open MirrorPeriods.Lattice Harmonic

variable {α : Type} {j : α} {T : Finset α}

def rowP (c : Chart) (j : α) (T : Finset α) : Lattice.Ring α :=
  match c with
  | .naive => 1 - vars ℤ T - X j
  | .trueMap => 1 - X j * (1 + vars ℤ T)

def carrier (j : α) (T : Finset α) (G : PS) : QRing α :=
  (1 - X j * sub T G)⁻¹

def rowF (c : Chart) (j : α) (T : Finset α) : QRing α :=
  carrier j T c.base * sub T c.initial

theorem carrier_unit (j : α) (T : Finset α) (G : PS) :
    (1 - X j * sub T G) * carrier j T G = 1 :=
  MvPowerSeries.mul_inv_cancel _ (by simp)

theorem rowP_const (c : Chart) (j : α) (T : Finset α) : constantCoeff (rowP c j T) = 1 := by
  cases c
  all_goals simp [rowP, const_vars]

theorem row_unit (c : Chart) (j : α) (T : Finset α) :
    rational (rowP c j T) * rowF c j T = 1 := by
  rw [rowF, mul_left_comm]
  suffices rational (rowP c j T) * sub T c.initial = 1 - X j * sub T c.base by
    rw [this, mul_comm, carrier_unit]
  have hx : rational (X j) = X j := by simp [rational]
  cases c
  all_goals simp [Chart.initial, Chart.base, rowP, hx, rational_vars, linear]
  rw [sub_mul, geom_unit]

theorem carrier_step (j : α) (T : Finset α) (G f : PS) :
    carrier j T G * sub T f =
      sub T f + X j * (carrier j T G * sub T (G*f)) := by
  rw [map_mul]
  linear_combination (sub T f) * carrier_unit j T G

theorem coeff_X_zero {k : Exp α} (h : k j = 0) (Y : QRing α) :
    coeff k (X j * Y) = 0 := by
  simp [X, coeff_monomial_mul, Finsupp.single_le_iff, h]

theorem coeff_shift (j : α) (k : Exp α) (n : ℕ) (Y : QRing α) :
    coeff (Finsupp.single j (n+1) + k) (X j * Y) =
      coeff (Finsupp.single j n + k) Y := by
  rw [Nat.add_comm n 1, Finsupp.single_add, add_assoc, X, coeff_add_monomial_mul, one_mul]

variable [DecidableEq α] [Fintype α]

theorem coeff_sub_out (hj : j ∉ T) (f : PS) (k : Exp α) (n : ℕ) :
    coeff (Finsupp.single j (n+1) + k) (sub T f) = 0 := by
  rw [coeff_sub, ite_eq_right]
  exact fun hs => hj (hs (Finsupp.mem_support_iff.mpr (by simp)))

theorem extract (hj : j ∉ T) (k : Exp α) (h : k j = 0) (G f : PS) (n : ℕ) :
    coeff (Finsupp.single j n + k) (carrier j T G * sub T f) =
      coeff k (sub T (G^n * f)) := by
  induction n generalizing f with
  | zero =>
    rw [Finsupp.single_zero, zero_add, carrier_step, map_add, coeff_X_zero h,
      add_zero, pow_zero, one_mul]
  | succ n ih =>
    rw [carrier_step, map_add, coeff_sub_out hj, zero_add, coeff_shift, ih, pow_succ, mul_assoc]

theorem erased (hj : j ∉ T) (k : Exp α) (f : PS) :
    coeff (k.erase j) (sub T f) =
      if k.support ⊆ insert j T then multi T k * PowerSeries.coeff (count T k) f else 0 := by
  have he (i : α) (hi : i ∈ T) : k.erase j i = k i :=
    Finsupp.erase_ne (fun h => hj (h ▸ hi))
  rw [coeff_sub, Finsupp.support_erase, multi, multi, Nat.multinomial_congr he, count, count,
    sum_congr (rfl : T = T) he]
  suffices he' : k.support.erase j ⊆ T ↔ k.support ⊆ insert j T by simp only [he']
  simp only [Finset.subset_iff, mem_erase, mem_insert]
  grind only

theorem extract_row (hj : j ∉ T) (k : Exp α) (G f : PS) :
    coeff k (carrier j T G * sub T f) =
      if k.support ⊆ insert j T then
        multi T k * PowerSeries.coeff (count T k) (G ^ k j * f) else 0 := by
  have e := extract hj (k.erase j) (by simp) G f (k j)
  simpa only [Finsupp.single_add_erase, erased hj] using e

theorem coeff_rowF (c : Chart) (hj : j ∉ T) (k : Exp α) :
    coeff k (rowF c j T) = if k.support ⊆ insert j T then
      multi T k * c.ordinary (k j) (count T k) else 0 := by
  rw [rowF, extract_row hj, (c.coefficients _ _).1]

theorem coeff_inserted (c : Chart) (hj : j ∉ T) (k : Exp α) :
    coeff k (rowF c j T * sub T (signedLog c.sign)) =
      if k.support ⊆ insert j T then multi T k * c.inserted (k j) (count T k) else 0 := by
  rw [rowF, mul_assoc, ← map_mul, extract_row hj, (c.coefficients _ _).2]

end MirrorPeriods.Variables
