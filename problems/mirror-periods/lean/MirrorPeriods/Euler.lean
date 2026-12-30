module

public import MirrorPeriods.Ghosts
public import Mathlib.RingTheory.PowerSeries.Exp

/-!
# Integral exponentials via finite Euler-factor removal

The series is mathlib's formal exponential composed with the specified
logarithm. The proof works in any target rational algebra, with no assumption
that it is a field. No infinite product or convergence assumption is needed.
-/

@[expose] public section
noncomputable section
open PowerSeries

namespace MirrorPeriods.Euler
open Gauss

variable {R S : Type*} [CommRing R] [CommRing S]
variable (ι : R →+* S) (q : ℕ → R)

def ghost : PowerSeries S :=
  mk fun n => if n = 0 then 0 else ι (q n)

def Solves (f : PowerSeries S) : Prop :=
  constantCoeff f = 1 ∧ (derivative f) * X = ghost ι q * f

def factor (d : ℕ) (c : S) : PowerSeries S := 1 - C c * X ^ d

variable {ι q} {f : PowerSeries S} {d n : ℕ}

theorem coeff_theta (f : PowerSeries S) (n : ℕ) :
    coeff n (derivative f * X) = coeff n f * n := by
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    rw [← pow_one (X : PowerSeries S), coeff_mul_X_pow, coeff_derivative, Nat.cast_succ]

theorem coeff_factor_mul' (d n : ℕ) (c : S) (f : PowerSeries S) :
    coeff n (factor d c * f) =
      coeff n f - (if d ≤ n then c * coeff (n-d) f else 0) := by
  rw [factor, sub_mul, one_mul, mul_right_comm (C c), map_sub, coeff_mul_X_pow', coeff_C_mul]

theorem coeff_factor_mul {n d : ℕ} (hd : d ≤ n) (c : S) (f : PowerSeries S) :
    coeff n (factor d c * f) = coeff n f - c * coeff (n-d) f := by
  rw [coeff_factor_mul', ite_eq_left hd]

theorem atom_step (hd : 0 < d) (c : R) (n : ℕ) :
    atom d c (n+d) = c * atom d c n := by
  simp [atom, Nat.add_div_right n hd, Nat.dvd_add_self_right, mul_ite, pow_succ, mul_comm, mul_assoc]

theorem ghost_atom_factor (ι : R →+* S) (hd : 0 < d) (c : R) :
    ghost ι (atom d c) * factor d (ι c) = C ((d:S) * ι c) * X^d := by
  refine PowerSeries.ext fun n => ?_
  rw [mul_comm, coeff_C_mul_X_pow]
  by_cases hn : d ≤ n
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    by_cases hk : k = 0
    · simp [hk, coeff_factor_mul (le_refl d), ghost, hd.ne', atom, Nat.div_self hd]
    · simp [coeff_factor_mul hn, ghost, hk, atom_step hd]
  · have hlt := Nat.lt_of_not_ge hn
    by_cases hz : n = 0
    · simp [coeff_factor_mul', hz, ghost, hd.ne', hd.ne]
    · simp [coeff_factor_mul', hn, hlt.ne, ghost, atom,
        Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hz) hlt]

theorem theta_factor (ι : R →+* S) (hd : 0 < d) (c : R) :
    derivative (factor d (ι c)) * X = -(ghost ι (atom d c) * factor d (ι c)) := by
  rw [ghost_atom_factor ι hd]
  refine PowerSeries.ext fun n => ?_
  rw [coeff_theta, factor, map_sub, coeff_one, coeff_C_mul_X_pow, map_neg, coeff_C_mul_X_pow]
  split_ifs with h0 hd'
  all_goals simp_all [mul_comm]

theorem ghost_sub (ι : R →+* S) (q r : ℕ → R) :
    ghost ι (q-r) = ghost ι q - ghost ι r := by
  refine PowerSeries.ext fun n => ?_
  simp [ghost, ite_sub_ite]

theorem Solves.remove (hf : Solves ι q f) (hd : 0 < d) (c : R) :
    Solves ι (q - atom d c) (factor d (ι c) * f) := by
  refine ⟨by simp [factor, hf.1, zero_pow hd.ne'], ?_⟩
  rw [ghost_sub, Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_mul, mul_assoc, hf.2,
    mul_assoc f, theta_factor ι hd]
  ring

variable [Algebra ℚ S]

def logSeries (ι : R →+* S) (q : ℕ → R) : PowerSeries S :=
  mk fun n => ι (q n) * algebraMap ℚ S (1 / n)

def exponential (ι : R →+* S) (q : ℕ → R) : PowerSeries S :=
  subst (logSeries ι q) (exp S)

@[simp] theorem logSeries_zero (ι : R →+* S) (q : ℕ → R) :
    constantCoeff (logSeries ι q) = 0 := by
  simp [← coeff_zero_eq_constantCoeff_apply, logSeries]

theorem theta_log (ι : R →+* S) (q : ℕ → R) :
    derivative (logSeries ι q) * X = ghost ι q := by
  refine PowerSeries.ext fun n => ?_
  by_cases hn : n = 0
  · simp [coeff_theta, hn, ghost]
  · rw [coeff_theta, logSeries, ghost, coeff_mk, coeff_mk, ite_eq_right hn, mul_assoc,
      ← map_natCast (algebraMap ℚ S), ← map_mul, one_div, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn),
      map_one, mul_one]

theorem solves_exp (ι : R →+* S) (q : ℕ → R) :
    Solves ι q (exponential ι q) := by
  constructor
  · simpa using! constantCoeff_subst_of_constantCoeff_zero
      (a := logSeries ι q) (logSeries_zero ι q) (exp S)
  rw [exponential, derivative_subst (HasSubst.of_constantCoeff_zero' (logSeries_zero ι q)),
    derivative_exp, mul_assoc, theta_log, mul_comm]

theorem unit_nat (S : Type*) [CommRing S] [Algebra ℚ S] (hn : 0 < n) : IsUnit (n:S) := by
  simpa only [map_natCast] using
    (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn.ne' : (n:ℚ) ≠ 0)).map (algebraMap ℚ S)

theorem Solves.zero (hf : Solves ι q f) (hn : 0 < n)
    (h : Vanishes q (n+1)) : coeff n f = 0 := by
  rw [← (unit_nat S hn).mul_left_eq_zero, ← coeff_theta, hf.2, coeff_mul]
  refine Finset.sum_eq_zero fun a ha => ?_
  have ha' := Finset.mem_antidiagonal.mp ha
  by_cases hz : a.1 = 0
  · simp [ghost, hz]
  · simp [ghost, h a.1 (Nat.pos_of_ne_zero hz) (by omega)]

theorem Solves.integral (hg : Glue R) (hq : Good q) (hf : Solves ι q f) (n : ℕ) :
    ∃ x : R, ι x = coeff n f := by
  induction n using Nat.strong_induction_on generalizing q f with
  | h n ih =>
    by_cases hz : n = 0
    · exact ⟨1, by rw [hz, coeff_zero_eq_constantCoeff_apply, hf.1, map_one]⟩
    refine Nat.decreasingInduction' (P := fun d =>
      ∀ {q : ℕ → R} {f : PowerSeries S}, Good q → Solves ι q f → Vanishes q d →
        ∃ x, ι x = coeff n f) ?_ (Nat.succ_pos n) ?_ hq hf (fun j hj h => by omega)
    · intro d hd hpos step q' f' hq' hf' hv
      obtain ⟨c, hc, hz'⟩ := hq'.remove hg hpos hv
      obtain ⟨x, hx⟩ := step hc (hf'.remove hpos c) hz'
      obtain ⟨y, hy⟩ := ih (n-d) (Nat.sub_lt (Nat.pos_of_ne_zero hz) hpos) hq' hf'
      exact ⟨x + c*y, by rw [map_add, map_mul, hx, hy, coeff_factor_mul
        (Nat.le_of_lt_succ hd), sub_add_cancel]⟩
    · exact fun _ hf₀ hv => ⟨0, (map_zero ι).trans (hf₀.zero (Nat.pos_of_ne_zero hz) hv).symm⟩

theorem integral (ι : R →+* S) (hg : Glue R) (hq : Good q) (n : ℕ) :
    ∃ x : R, ι x = coeff n (exponential ι q) :=
  (solves_exp ι q).integral hg hq n

end MirrorPeriods.Euler
