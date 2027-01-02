/-
Model ID: GPT-6 (exact ID unavailable)
Complex specialization of the coefficient criterion.
-/
import Semisimple
import Unitary
import Mathlib.Analysis.SpecialFunctions.Log.Base

noncomputable section
namespace BKN.ComplexShell
open BKN.LocalFactors

def ops : Anchored.Ops ℂ where
  zero := 0
  add := (· + ·)
  mul := (· * ·)
  addZero := add_zero _
  mulZero := mul_zero
  dist := mul_add
  swap := add_add_add_comm

theorem difference (a b x y z : ℂ) :
    (z - b*y) - a*(y-b*x) = (z-a*y) - b*(y-a*x) := by
  ring

theorem separate (a b : ℂˣ) (x y : ℂ) (ne : b ≠ a) (f : y - a*x = 0) (g : y - b*x = 0) :
    x = 0 := by
  have he := (sub_eq_zero.mp g).symm.trans (sub_eq_zero.mp f)
  exact (mul_eq_mul_right_iff.mp he).resolve_left (fun eq => ne (Units.ext eq))


def factors : LinearFactor ops ℂˣ where
  diff a y x := y - a*x
  zero a := sub_eq_zero.mpr (mul_zero (a : ℂ)).symm
  commute a b := difference a b
  separate := separate

theorem additive : factors.Additive :=
  fun a x y z w =>
    show x + y - a*(z+w) = x-a*z + (y-a*w) from
      (congrArg (x + y - ·) (mul_add (a : ℂ) z w)).trans (add_sub_add_comm _ _ _ _)

def euler : Euler factors where
  one := 1
  geom a n := (a:ℂ)^n
  head a := pow_zero (a:ℂ)
  nonzero a n := pow_ne_zero n a.ne_zero
  geometric a n := sub_eq_zero.mpr (pow_succ' (a:ℂ) n)
  monic a x := (congrArg (x - ·) (mul_zero (a:ℂ))).trans (sub_zero _)
  cancel _ _ _ _ := sub_left_inj.mp

variable {q : ℝ}

def degree (q : ℝ) (x : ℂˣ) : ℤ := ⌊2 * Real.logb q ‖(x:ℂ)‖⌋

def prime (h : 1 < q) : ℂˣ :=
  Units.mk0 (q : ℂ) (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans h).ne')

theorem degree_mul (h : 1 < q) (x : ℂˣ) :
    degree q (prime h * x) = degree q x + 2 := by
  have hq := zero_lt_one.trans h
  have hp : ‖(prime h : ℂ)‖ = q := (Complex.norm_real q).trans (Real.norm_of_nonneg hq.le)
  rw [degree, degree, Units.val_mul, norm_mul, hp, Real.logb_mul hq.ne' (norm_ne_zero_iff.mpr x.ne_zero), Real.logb_self_eq_one h]
  rw [mul_add, mul_one, add_comm (2:ℝ)]
  simp

def scale (h : 1 < q) : Scale ℂˣ where
  q := (prime h * ·)
  gain x := (degree q x).toNat
  loss x := (-degree q x).toNat
  growth x := by
    have := degree_mul h x
    omega

def back (h : 1 < q) : (scale h).Back where
  inv := ((prime h)⁻¹ * ·)
  right := mul_inv_cancel_left (prime h)
  left := inv_mul_cancel_left (prime h)

def Tempered (q : ℝ) (b : StringBlock ℂˣ) : Prop :=
  ‖(b.a:ℂ)‖ = q ^ (-(b.n:ℝ)/2)

theorem unitary (h : 1 < q) {b : StringBlock ℂˣ} (e : Tempered q b) :
    (scale h).Unitary b := by
  have u : 2 * Real.logb q ‖(b.a:ℂ)‖ = -(b.n:ℝ) := by
    rw [e, Real.logb_rpow (zero_lt_one.trans h) h.ne']
    ring
  change (degree q b.a).toNat + b.n = (-degree q b.a).toNat
  have w := Int.floor_intCast (R := ℝ) (-(b.n:ℤ))
  rw [Int.cast_neg,Int.cast_natCast] at w
  unfold degree
  rw [u,w]
  omega

/-- A single generic unitary twist detects every nonzero Laurent row.
Its existence gives the field 'avoid' in the expansion data. -/
theorem avoid {ι : Type} [Fintype ι] [DecidableEq ι] {G : Set (ι → Circle)}
    (ho : IsOpen G) (hd : Dense G)
    (P : ℕ → (ι → Circle) → ℂ) (hc : ∀ n, Continuous (P n))
    (hp : ∀ n, Locality.LaurentSlices (P n)) :
    ∃ y ∈ G, ∀ n, P n y = 0 → ∀ x, P n x = 0 :=
  let U : ℕ → Set (ι → Circle) := fun n => {_x | ∀ y, P n y = 0} ∪ {x | P n x ≠ 0}
  let openU : ∀ n, IsOpen (U n) := fun n =>
    isOpen_const.union (isOpen_ne_fun (hc n) continuous_const)
  let denseU : ∀ n, Dense (U n) := fun n =>
    Classical.byCases (p := ∀ y, P n y = 0)
      (fun h => dense_univ.mono fun _ _ => Or.inl h)
      (fun h => (Locality.denseRow (P n) (hp n) (not_forall.mp h)).mono fun _ hx => Or.inr hx)
  let ua := BaireSpace.baire_property U openU denseU
  let ⟨x,hx,h⟩ := (hd.inter_of_isOpen_left ua ho).nonempty
  ⟨x,hx,fun n hn => Or.resolve_right (Set.mem_iInter.mp h n) (not_not.mpr hn)⟩

/-- The discrete series computation for the diagonal ratio now uses
ordinary powers and complex coefficients, with no abstract scalar laws. -/
theorem gammaForces (h : 1 < q) (l : List (StringBlock ℂˣ))
    (u : ∀ b, b ∈ l → Tempered q b) (series : ℕ → ℂ)
    (eq : ∀ n, factors.multiply ((scale h).base l) series n =
      factors.multiply (((scale h).base l).map (prime h * ·)) euler.delta n)
    (k : List ℂˣ) (c : factors.Clear k series) :
    ∀ x, count x (Scale.den l) ≤ count x k :=
  (scale h).fullPoles euler l (fun _ e => unitary h (u _ e)) series eq k c

end BKN.ComplexShell
#print axioms BKN.ComplexShell.unitary
#print axioms BKN.ComplexShell.gammaForces
#print axioms BKN.ComplexShell.avoid
