/-
Model ID: GPT-6 (exact ID unavailable)
Agreement of the core sequence test with polynomial numerators of
complex formal power series. Initial zero terms need no convention.
-/
import ComplexShell
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

noncomputable section
namespace BKN.ComplexShell
open BKN.LocalFactors
open scoped Polynomial PowerSeries

abbrev Series := PowerSeries ℂ
abbrev Poly := Polynomial ℂ
abbrev gen (f : ℕ → ℂ) : Series := PowerSeries.mk f

def line (a : ℂˣ) : Poly := 1 - Polynomial.C (a:ℂ) * Polynomial.X

def det : List ℂˣ → Poly
  | [] => 1
  | a::l => line a * det l

def Clears (D : Poly) (s : Series) : Prop := ∃ p : Poly, (D : Series) * s = p

open PowerSeries (coeff coeff_mk coeff_C_mul)

theorem genPad (a : ℂˣ) (f : ℕ → ℂ) :
    gen (factors.pad a f) = (line a : Series) * gen f := by
  rw [line, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
    Polynomial.coe_X, sub_mul,one_mul,mul_assoc]
  apply PowerSeries.ext
  rintro (_|n)
  · simp [gen,LinearFactor.pad]
  · simp only [gen, coeff_mk, LinearFactor.pad, map_sub, coeff_C_mul, PowerSeries.coeff_succ_X_mul]
    rfl

theorem genMultiply : ∀ l f, gen (factors.multiply l f) = (det l : Series) * gen f
  | [], f => by simp [LinearFactor.multiply,det]
  | a::l, f =>
    (genMultiply l (factors.pad a f)).trans
      ((congrArg ((det l : Series) * ·) (genPad a f)).trans
        ((mul_assoc _ _ _).symm.trans
          (congrArg (· * gen f) ((mul_comm _ _).trans (Polynomial.coe_mul _ _).symm))))

theorem ends (f : ℕ → ℂ) :
    ops.Ends f ↔ ∃ p : Poly, gen f = p := by
  constructor
  · rintro ⟨N,H⟩
    refine ⟨PowerSeries.trunc N (gen f), PowerSeries.ext (fun n => ?_)⟩
    rw [Polynomial.coeff_coe,PowerSeries.coeff_trunc]
    by_cases h : n < N
    · rw [if_pos h]
    rw [if_neg h, gen, coeff_mk]
    exact (congrArg f (Nat.sub_add_cancel (le_of_not_gt h)).symm).trans (H (n-N))
  · rintro ⟨p,hp⟩
    refine ⟨p.natDegree + 1,fun n => ?_⟩
    change f _ = 0
    rw [← coeff_mk (n+(p.natDegree+1)) f, show PowerSeries.mk f = (p : Series) from hp, Polynomial.coeff_coe]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_left _ _))

theorem clear_iff (l : List ℂˣ) (f : ℕ → ℂ) :
    factors.Clear l f ↔ Clears (det l) (gen f) :=
  let a : factors.Clear l f ↔ ops.Ends (factors.multiply l f) :=
    ⟨factors.restorePad l f, factors.peelPad l f⟩
  a.trans ((ends _).trans (exists_congr (fun _ => ⟨fun h => (genMultiply l f).symm.trans h,fun h => (genMultiply l f).trans h⟩)))

theorem delta : gen euler.delta = 1 :=
  let entries : ∀ n, euler.delta n = if n = 0 then 1 else 0 :=
    fun n => match n with
    | 0 => rfl
    | _+1 => rfl
  PowerSeries.ext (fun n => (coeff_mk n _).trans
    ((entries n).trans (PowerSeries.coeff_one n).symm))

theorem gammaEquation (l r : List ℂˣ) (f : ℕ → ℂ) :
    ((det l : Series) * gen f = (det r : Series)) ↔
      ∀ n, factors.multiply l f n = factors.multiply r euler.delta n :=
  let e := (genMultiply r euler.delta).trans
    ((congrArg ((det r : Series) * ·) delta).trans (mul_one _))
  ⟨fun h n => (coeff_mk n (factors.multiply l f)).symm.trans
    ((congrArg (coeff n) ((genMultiply l f).trans (h.trans e.symm))).trans (coeff_mk n _)),
   fun h => (genMultiply l f).symm.trans
     ((congrArg gen (funext h)).trans e)⟩

theorem gammaLower {q : ℝ} (h : 1 < q) (l : List (StringBlock ℂˣ))
    (u : ∀ b, b ∈ l → Tempered q b) (f : ℕ → ℂ)
    (eq : (det ((scale h).base l) : Series) * gen f =
        (det (((scale h).base l).map (prime h * ·)) : Series))
    (k : List ℂˣ) (c : Clears (det k) (gen f)) :
    ∀ x, count x (Scale.den l) ≤ count x k :=
  gammaForces h l u f ((gammaEquation _ _ f).mp eq) k ((clear_iff k f).mpr c)

end BKN.ComplexShell
#print axioms BKN.ComplexShell.clear_iff
#print axioms BKN.ComplexShell.gammaLower
