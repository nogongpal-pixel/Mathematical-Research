module

public import MirrorPeriods.Support
public import MirrorPeriods.Ghosts

/-!
# Arithmetic of the integral multivariate series ring

Reduction modulo a prime identifies our lattice dilation with the
Frobenius map. The exponent set of coefficient variables can be infinite.
-/

@[expose] public section
noncomputable section
open MvPowerSeries
namespace MirrorPeriods.Lattice
open Gauss

variable {α ι : Type} {w : Wt α ι} {D : Set (ι → ℝ)} {p : ℕ}
variable {P U : Ring α}

def inv1 (f : Ring α) : Ring α := invOfUnit f 1
def normalizer (w : Wt α ι) (P : Ring α) : Ring α := inv1 (proj w (inv1 P))
def expect (w : Wt α ι) (P H : Ring α) : Ring α :=
  normalizer w P * proj w (inv1 P * H)

def moments (w : Wt α ι) (P U : Ring α) (a : ℤ) (n : ℕ) : Ring α :=
  (a : Ring α) * expect w P (U ^ n)

theorem dvd_iff_coeff (n : ℕ) (f : Ring α) :
    (n : Ring α) ∣ f ↔ ∀ k, (n:ℤ) ∣ coeff k f := by
  rw [← map_natCast (C (σ := α) (R := ℤ))]
  constructor
  · rintro ⟨y,rfl⟩ k
    exact ⟨coeff k y, coeff_C_mul _ _ _⟩
  · intro h
    choose g hg using h
    exact ⟨g, MvPowerSeries.ext fun k => (hg k).trans (coeff_C_mul k g _).symm⟩

theorem glue (α : Type) : Glue (Ring α) := by
  intro d _ f h
  refine (dvd_iff_coeff d f).mpr fun k => Int.natCast_dvd.mpr
    ((Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr fun p r hp hr => Int.natCast_dvd.mp ?_)
  exact (dvd_iff_coeff (p^r) f).mp (by simpa only [Nat.cast_pow] using h p r hp hr) k

theorem lift (hp : p.Prime) : IsLift p (expand (σ := α) (R := ℤ) p hp.ne_zero).toRingHom := by
  have : Fact p.Prime := ⟨hp⟩
  refine fun X => (dvd_iff_coeff p _).mpr fun k =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_
  let g := Int.castRingHom (ZMod p)
  change g (coeff k (X ^ p - expand p hp.ne_zero X)) = 0
  have he := FiniteField.MvPowerSeries.expand_card (MvPowerSeries.map g X)
  simp only [ZMod.card] at he
  rw [← coeff_map, map_sub, map_pow, map_expand, he, sub_self, map_zero]

theorem unit (hP : constantCoeff P = 1) : P * inv1 P = 1 :=
  mul_invOfUnit P 1 hP

theorem const_proj (w : Wt α ι) (P : Ring α) :
    constantCoeff (proj w P) = constantCoeff P := by
  simp only [← coeff_zero_eq_constantCoeff_apply, proj, coeff_pick, map_zero, ite_true]

theorem good_moments_contracting (hD : Contracting D) (hP : Supported w D P) (hc : constantCoeff P = 1)
    (U : Ring α) (a : ℤ) : Good (moments w P U a) := by
  refine Good.scale (q := fun n => expect w P (U^n)) ?_ a
  intro p hp
  refine ⟨_, lift hp, normalized_congruences hp.pos (lift hp) (unit hc)
    (unit ?_) (separated_contracting hp.pos hD hP) U⟩
  simp [const_proj, inv1, constantCoeff_invOfUnit]

theorem good_moments (hD : Fano D) (hP : Supported w D P) (hc : constantCoeff P = 1)
    (U : Ring α) (a : ℤ) : Good (moments w P U a) :=
  good_moments_contracting hD.contracting hP hc U a

theorem order_proj (w : Wt α ι) (P : Ring α) : P.order ≤ (proj w P).order :=
  le_order fun k hk => by simp [proj, coeff_pick, coeff_of_lt_order hk]

theorem order_expect (w : Wt α ι) (P H : Ring α) : H.order ≤ (expect w P H).order :=
  le_trans (le_trans (le_trans le_add_self le_order_mul) (order_proj w (inv1 P * H)))
    (le_trans le_add_self le_order_mul)

theorem order_moments (w : Wt α ι) (P : Ring α) (hu : constantCoeff U = 0) (a : ℤ) (n : ℕ) :
    ↑n ≤ (moments w P U a n).order :=
  (le_order_pow_of_constantCoeff_eq_zero n hu).trans
    ((order_expect w P (U^n)).trans (le_trans le_add_self le_order_mul))

end MirrorPeriods.Lattice
