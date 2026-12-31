module

public import MirrorPeriods.Master

/-!
# From normalized moments to a ratio of projected series

For the two signs this gives -log(1-S) and log(1+S), respectively.
Coefficientwise finite sums allow multiplication and projection before
or after summing. No continuity of an abstract linear map is assumed.
-/

@[expose] public section
noncomputable section
open MvPowerSeries Finset
open scoped Classical

namespace MirrorPeriods.Lattice

variable {α ι : Type} {w : Wt α ι} {P U S : Ring α} {F : QRing α}

def part (w : Wt α ι) (v : ι → ℤ) (f : QRing α) : QRing α :=
  fun k => if w k = v then coeff k f else 0

theorem coeff_part (w : Wt α ι) (v : ι → ℤ) (f : QRing α) (k : α →₀ ℕ) :
    coeff k (part w v f) = if w k = v then coeff k f else 0 := rfl

def signedLog (s : ℤ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (s:ℚ)^(n+1) / n

def Sums (f : ℕ → QRing α) (x : QRing α) : Prop :=
  ∀ (k : α →₀ ℕ) (N : ℕ), k.degree ≤ N →
    coeff k x = ∑ i ∈ range (N+1), coeff k (f i)

theorem part_C (w : Wt α ι) (v : ι → ℤ) (c : ℚ) (x : QRing α) :
    part w v (x * C c) = part w v x * C c := MvPowerSeries.ext fun k => by
  simp [coeff_part, coeff_mul_C, ite_mul]

theorem part_rational (w : Wt α ι) (v : ι → ℤ) (X : Ring α) :
    part w v (rational X) = rational (pick w v X) := MvPowerSeries.ext fun k => by
  simp [coeff_part, coeff_rational, coeff_pick]

theorem const_rational (X : Ring α) :
    constantCoeff (rational X) = ((constantCoeff X : ℤ) : ℚ) := constantCoeff_map _ _

theorem normal_rational (w : Wt α ι) (P : Ring α) :
    rational (normalizer w P) = (part w 0 (rational (inv1 P)))⁻¹ := by
  have h : constantCoeff (proj w (inv1 P)) = 1 := by
    simp [const_proj, inv1, constantCoeff_invOfUnit]
  rw [part_rational, ← proj, MvPowerSeries.eq_inv_iff_mul_eq_one]
  · rw [mul_comm, normalizer, ← map_mul, unit h, map_one]
  · simp [const_rational, h]

theorem Sums.mul {f : ℕ → QRing α} (h : Sums f F) (x : QRing α) :
    Sums (fun n => x * f n) (x*F) := by
  intro k N hN
  simp only [coeff_mul]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [h p.2 N, mul_sum]
  exact le_trans le_add_self (by simpa only [← mem_antidiagonal.mp hp, map_add] using hN)

theorem Sums.proj {f : ℕ → QRing α} (h : Sums f F) (w : Wt α ι) (v : ι → ℤ) :
    Sums (fun n => part w v (f n)) (part w v F) := by
  intro k N hN
  simp only [coeff_part, h k N hN, ite_sum_zero]

theorem Sums.subst {x : QRing α} (hx : constantCoeff x = 0) (g : PowerSeries ℚ) :
    Sums (fun n => x^n * C (PowerSeries.coeff n g)) (PowerSeries.subst x g) := by
  intro k N h
  rw [PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero hx)]
  simp only [coeff_mul_C, mul_comm (coeff k _), smul_eq_mul]
  refine finsum_eq_sum_of_support_subset _ fun d hd => mem_range.mpr (by_contra fun hn => hd ?_)
  exact mul_eq_zero_of_right _ (coeff_of_lt_order (lt_of_lt_of_le
    (Nat.cast_lt.mpr (by omega : k.degree < d)) (le_order_pow_of_constantCoeff_eq_zero d hx)))

theorem scaled_term (w : Wt α ι) (P S : Ring α) (s : ℤ) (n : ℕ) :
    rational (normalizer w P) *
      part w 0 (rational (inv1 P) * (rational S^n * C (PowerSeries.coeff n (signedLog s)))) =
    rational (moments w P ((s:Ring α) * S) s n) * C ((1:ℚ)/n) := by
  rw [moments, expect, map_mul, map_intCast, map_mul, proj, ← part_rational,
    map_mul, map_pow, map_mul, map_intCast, mul_pow]
  have e : ((s:QRing α)^n) * rational S^n = rational S^n * C ((s:ℚ)^n) := by
    simp [mul_comm]
  rw [e, ← mul_assoc (rational (inv1 P)), ← mul_assoc (rational (inv1 P)), part_C, part_C]
  simp only [signedLog, PowerSeries.coeff_mk, pow_succ, div_eq_mul_inv, map_mul, map_pow, map_intCast, one_mul]
  ac_rfl

theorem logarithm_eq (w : Wt α ι) (P : Ring α) (hS : constantCoeff S = 0) (s : ℤ) :
    logarithm w P ((s:Ring α) * S) s =
      (part w 0 (rational (inv1 P)))⁻¹ *
        part w 0 (rational (inv1 P) * PowerSeries.subst (rational S) (signedLog s)) := by
  have hz : constantCoeff (rational S) = 0 := by simp [const_rational, hS]
  have hs := (((Sums.subst hz (signedLog s)).mul (rational (inv1 P))).proj w 0).mul
    (rational (normalizer w P))
  refine MvPowerSeries.ext fun k => ?_
  rw [← normal_rational, hs k _ le_rfl, coeff_logarithm]
  simp only [scaled_term, coeff_mul_C, coeff_rational, div_eq_mul_inv, one_mul]

/-- Specialize to the signed logarithmic insertion before projecting. -/
theorem signed_integral_contracting {D : Set (ι → ℝ)} (hD : Contracting D) (hP : Supported w D P)
    (hc : constantCoeff P = 1) (hF : rational P * F = 1)
    (hS : constantCoeff S = 0) (s : ℤ) :
    Integral (expSeries (part w 0 (F * PowerSeries.subst (rational S) (signedLog s)) *
      (part w 0 F)⁻¹)) := by
  have hF' : rational (inv1 P) = F := by
    rw [← one_mul F, ← map_one rational, ← unit hc, map_mul, mul_comm (rational P), mul_assoc, hF, mul_one]
  rw [← hF', mul_comm, ← logarithm_eq w P hS]
  exact master_contracting hD hP hc (by simp [hS]) s

theorem signed_integral {D : Set (ι → ℝ)} (hD : Fano D) (hP : Supported w D P)
    (hc : constantCoeff P = 1) (hF : rational P * F = 1)
    (hS : constantCoeff S = 0) (s : ℤ) :
    Integral (expSeries (part w 0 (F * PowerSeries.subst (rational S) (signedLog s)) *
      (part w 0 F)⁻¹)) :=
  signed_integral_contracting hD.contracting hP hc hF hS s

end MirrorPeriods.Lattice
