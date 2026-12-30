module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.NumberTheory.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# A finite Frobenius decomposition for normalized projections

All divisibilities are in an ordinary commutative ring. No division by p is used.
The auxiliary block numbered i below has length i + 1 in the paper.
-/

@[expose] public section
noncomputable section

namespace MirrorPeriods.Gauss

variable {R : Type*} [CommRing R] {p : ℕ}

open Finset

def truncPower (p : ℕ) (P : R) (n : ℕ) : R := P ^ (p ^ n - 1)

def block (p : ℕ) (σ : R →+* R) (P : R) (n : ℕ) : R :=
  truncPower p P (n+1) - ∑ i ∈ range n,
    if _h : i < n then block p σ P i * (σ ^ (i+1)) (truncPower p P (n-i)) else 0
termination_by n

def IsLift (p : ℕ) (σ : R →+* R) : Prop := ∀ x : R, (p : R) ∣ x ^ p - σ x

def Separated (p : ℕ) (σ : R →+* R) (π : R →+ R) (P : R) : Prop :=
  ∀ (i : ℕ) (Y : R), π (block p σ P i * (σ ^ (i+1)) Y) =
    π (block p σ P i) * (σ ^ (i+1)) (π Y)

def moment (p : ℕ) (π : R →+ R) (F J H : R) (n : ℕ) : R :=
  J * π (F * H ^ (p ^ n))

variable {σ : R →+* R} {π : R →+ R} {P F J : R}

def Recurrence (p : ℕ) (σ : R →+* R) (b D : ℕ → R) : Prop :=
  ∀ n : ℕ, (p : R) ^ (n + 1) ∣
    D (n+1) - ∑ i ∈ range (n+1), b i * (σ ^ (i+1)) (D (n-i))

theorem project_dvd (π : R →+ R) {x : R} {n : ℕ} (h : (p : R)^n ∣ x) :
    (p : R)^n ∣ π x := by
  obtain ⟨y, rfl⟩ := h
  exact ⟨π y, by simp only [← Nat.cast_pow, ← nsmul_eq_mul, map_nsmul]⟩

theorem telescope {f : ℕ → R} {n : ℕ}
    (h : ∀ j < n, (p : R)^(j+1) ∣ f (j+1) - σ (f j)) (i : ℕ) (hi : i ≤ n) :
    (p : R)^(n-i+1) ∣ f n - (σ ^ i) (f (n-i)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hstep := map_dvd (σ ^ i) (h (n-(i+1)) (by omega))
    rw [map_pow, map_natCast, map_sub, show n-(i+1)+1 = n-i by omega] at hstep
    rw [show n-(i+1)+1 = n-i by omega, pow_succ σ,
      ← sub_add_sub_cancel (f n) ((σ ^ i) (f (n-i)))]
    exact dvd_add ((pow_dvd_pow _ (Nat.le_succ _)).trans (ih (by omega))) hstep

theorem chain {f : ℕ → R} {n : ℕ}
    (h : ∀ j < n, (p : R)^(j+1) ∣ f (j+1) - σ (f j)) (i : ℕ) (hi : i ≤ n) :
    (p : R)^(n-i+1) ∣ (σ ^ (i+1)) (f (n-i)) - σ (f n) := by
  have e := map_dvd σ (telescope h i hi)
  rw [map_pow, map_natCast, map_sub, dvd_sub_comm] at e
  rw [pow_succ' σ]
  exact e

theorem quotient {b D : ℕ → R} {A : R} (hb : ∀ i, (p : R)^i ∣ b i)
    (hd : Recurrence p σ b D) (ha : Recurrence p σ b (fun _ => A))
    (hj : A * J = 1) (n : ℕ) :
    (p : R) ^ (n+1) ∣ J * D (n+1) - σ (J * D n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let Y := σ (J * D n)
    have step (i : ℕ) (hi : i ∈ range (n+1)) :
        (p : R)^(n+1) ∣
        b i * (σ ^ (i+1)) (D (n-i)) - b i * (σ ^ (i+1)) A * Y := by
      have e := chain (f := fun j => J * D j) ih i (Nat.le_of_lt_succ (mem_range.mp hi))
      have u := mul_dvd_mul (dvd_mul_of_dvd_left (hb i) ((σ ^ (i+1)) A)) e
      rw [← pow_add, ← Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi)),
        mul_sub, mul_assoc (b i), ← map_mul, ← mul_assoc A, hj, one_mul] at u
      exact u
    have hsum := Finset.dvd_sum step
    rw [sum_sub_distrib, ← sum_mul] at hsum
    have u := dvd_sub (dvd_add (hd n) hsum) (dvd_mul_of_dvd_left (ha n) Y)
    rw [sub_add_sub_cancel, sub_mul, sub_sub_sub_cancel_right] at u
    simpa only [mul_sub, ← mul_assoc J A, mul_comm J A, hj, one_mul] using dvd_mul_of_dvd_right u J

theorem lift_gap (hs : IsLift p σ) (x : R) {n i : ℕ} (hi : i ≤ n) :
    (p : R) ^ (n-i+1) ∣ x ^ p ^ n - (σ ^ i) (x ^ p ^ (n-i)) := by
  refine telescope (f := fun j => x ^ (p ^ j)) (fun j _ => ?_) i hi
  simpa only [pow_succ' p j, pow_mul, map_pow] using dvd_sub_pow_of_dvd_sub (hs x) j

theorem block_eq (p : ℕ) (σ : R →+* R) (P : R) (n : ℕ) :
    block p σ P n = truncPower p P (n+1) - ∑ i ∈ range n,
      block p σ P i * (σ ^ (i+1)) (truncPower p P (n-i)) := by
  rw [block]
  exact congrArg (truncPower p P (n+1) - ·) (sum_congr rfl fun i hi => dite_eq_left (mem_range.mp hi))

theorem decompose (p : ℕ) (σ : R →+* R) (P : R) (n : ℕ) :
    truncPower p P (n+1) = ∑ i ∈ range (n+1),
      block p σ P i * (σ ^ (i+1)) (truncPower p P (n-i)) := by
  rw [sum_range_succ, Nat.sub_self, block_eq p σ P n]
  simp [truncPower]

/-- The same comparison carries P^(p-1) for the induction and F*H for the application. -/
theorem transport (hs : IsLift p σ) (P x : R) (n : ℕ)
    (hb : ∀ i < n+1, (p : R) ^ i ∣ block p σ P i) :
    (p : R)^(n+1) ∣ truncPower p P (n+1) * x ^ p ^ (n+1) -
      ∑ i ∈ range (n+1), block p σ P i *
        (σ ^ (i+1)) (truncPower p P (n-i) * x ^ p ^ (n-i)) := by
  rw [decompose p σ P n, sum_mul, ← sum_sub_distrib]
  refine dvd_sum fun i hi => ?_
  rw [map_mul, ← mul_assoc, ← mul_sub]
  have hd := mul_dvd_mul (dvd_mul_of_dvd_left (hb i (mem_range.mp hi))
    ((σ ^ (i+1)) (truncPower p P (n-i)))) (lift_gap hs x (Nat.succ_le_of_lt (mem_range.mp hi)))
  simpa only [Nat.succ_sub_succ_eq_sub, ← pow_add, ← Nat.add_assoc,
    Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))] using hd

theorem trunc_step (hp : 0 < p) (P : R) (n : ℕ) :
    truncPower p P n * (P ^ (p-1)) ^ p ^ n = truncPower p P (n+1) := by
  rw [truncPower, truncPower, ← pow_mul, ← pow_add, Nat.sub_mul, one_mul, pow_succ' p n]
  have he := Nat.le_mul_of_pos_left (p ^ n) hp
  have hpos := pow_pos hp n
  exact congrArg (P ^ ·) (by omega)

theorem block_dvd (hs : IsLift p σ) (hp : 0 < p) (P : R) (n : ℕ) :
    (p : R) ^ n ∣ block p σ P n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact pow_zero (p : R) ▸ one_dvd _
    | succ n =>
      have e := transport hs P (P^(p-1)) n ih
      simp only [trunc_step hp] at e
      rw [block_eq p σ P (n+1)]
      convert e using 2
      refine sum_congr rfl fun i hi => ?_
      rw [Nat.succ_sub (Nat.le_of_lt_succ (mem_range.mp hi))]

theorem cancel_power (hp : 0 < p) (hPF : P * F = 1) (H : R) (n : ℕ) :
    truncPower p P n * (F * H) ^ p ^ n = F * H ^ p ^ n := by
  rw [truncPower, mul_pow, ← mul_assoc]
  rw [← pow_sub_one_mul (pow_ne_zero n hp.ne') F, ← mul_assoc, ← mul_pow, hPF, one_pow, one_mul]

theorem project (hp : 0 < p) (hs : IsLift p σ) (hPF : P * F = 1)
    (hsep : Separated p σ π P) (H : R) :
    Recurrence p σ (fun i => π (block p σ P i)) (fun n => π (F * H ^ (p ^ n))) := by
  intro n
  have t := project_dvd π (transport hs P (F * H) n (fun i _ => block_dvd hs hp P i))
  simpa only [cancel_power hp hPF, map_sub, map_sum, hsep _] using t

/-- The normalized moments have Gauss congruences. -/
theorem normalized (hp : 0 < p) (hs : IsLift p σ) (hPF : P * F = 1)
    (hA : π F * J = 1) (hsep : Separated p σ π P) (H : R) (n : ℕ) :
    (p : R) ^ (n+1) ∣ moment p π F J H (n+1) - σ (moment p π F J H n) := by
  refine quotient (fun i => project_dvd π (block_dvd hs hp P i))
    (project hp hs hPF hsep H) ?_ hA n
  simpa using project hp hs hPF hsep 1

/-- The congruences are imposed at positive indices. No coprimality is needed. -/
def Congruences (p : ℕ) (σ : R →+* R) (q : ℕ → R) : Prop :=
  ∀ h : ℕ, 0 < h → ∀ n : ℕ,
    (p : R)^(n+1) ∣ q (h * p^(n+1)) - σ (q (h * p^n))

theorem normalized_congruences (hp : 0 < p) (hs : IsLift p σ) (hPF : P * F = 1)
    (hA : π F * J = 1) (hsep : Separated p σ π P) (H : R) :
    Congruences p σ (fun n => J * π (F * H ^ n)) := by
  intro h _ n
  simpa only [moment, pow_mul] using normalized hp hs hPF hA hsep (H ^ h) n

end MirrorPeriods.Gauss
