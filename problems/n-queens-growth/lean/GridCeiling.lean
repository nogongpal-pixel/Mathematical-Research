import GridStirling
import GridBridge
import GridLift

/-! Finite arithmetic for a variational upper bound. The ceiling is
an inequality for a single ordinary fractional board at a time.
Its statement contains no queen-solution counts or limits of counts. -/
namespace QueensGrid
open QueensGrowth QueensUpper

/-- For every upper rational test u/v on the ordinary normalized root,
the entropy of an admissible n by n step grid is at most
n log(nu/v) + 3n. The exponential constant is expressed via the upper
Euler approximants (1+1/b)^(b+1). -/
def Ceiling (U : Test) : Prop :=
  ∀ n, 0 < n → ∀ D, 0 < D → ∀ X, Admissible n D X →
    ∀ t, n-1 ≤ t → t ≤ n → ∀ u v, U u v → ∀ b : Nat, 0 < b →
    massPower n t D * ((b^(b+1))^(3*n) * v^n)^D ≤
      gridMoment t D X * (((b+1)^(b+1))^(3*n) * (u*n)^n)^D

theorem price {a b u v n p : Nat} (hb : 0 < b)
    (gap : (u*b)^p ≤ 2*(a*v)^p) (test : (a*n)^n ≤ b^n * Q n) :
    ((u*n)^n)^p ≤ 2^n * (v^n * Q n)^p := by
  have h := Nat.mul_le_mul_right (n^p) gap
  rw [← Nat.mul_pow (u*b), Nat.mul_assoc 2,← Nat.mul_pow (a*v),
      Nat.mul_right_comm u b, Nat.mul_right_comm a v] at h
  have g := Nat.pow_le_pow_left h n
  rw [pow_flip, Nat.mul_pow 2, pow_flip (a*n*v), Nat.mul_pow (u*n),
    Nat.mul_pow (a*n), Nat.mul_pow ((u*n)^n), Nat.mul_pow ((a*n)^n)] at g
  apply Nat.le_of_mul_le_mul_right (c := (b^n)^p) _ (Nat.pow_pos (Nat.pow_pos hb))
  refine Nat.le_trans g ?_
  refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left test _))) ?_
  rw [Nat.mul_pow (b^n),Nat.mul_pow (v^n)]
  exact Nat.le_of_eq (by ac_rfl)

theorem two_errors {A B x y s t v u D q z p : Nat}
    (hx : 0 < x) (hv : 0 < v)
    (h : A * (x*v)^D ≤ B * (y*u)^D)
    (h₁ : (y*s)^(2*p) ≤ z * (x*t)^(2*p))
    (h₂ : u^(2*p) ≤ z * (v*q)^(2*p)) :
    (A * s^D)^p ≤ z^D * (B * t^D * q^D)^p := by
  have step : (A*s^D) * (x*v)^D ≤ B * ((y*s)*u)^D := by
    rw [Nat.mul_right_comm]
    refine Nat.le_trans (Nat.mul_le_mul_right _ h) ?_
    rw [Nat.mul_assoc,← Nat.mul_pow,Nat.mul_right_comm y]
    exact Nat.le_refl _
  have g : ((y*s)*u)^(2*p) ≤ z^2 * ((x*v)*(t*q))^(2*p) := by
    rw [Nat.mul_pow]
    refine Nat.le_trans (Nat.mul_le_mul h₁ h₂) ?_
    rw [Nat.pow_two, Nat.mul_mul_mul_comm x v, Nat.mul_pow (x*t)]
    exact Nat.le_of_eq (by ac_rfl)
  have fin := Nat.pow_le_pow_left step (2*p)
  rw [Nat.mul_pow _ ((x*v)^D), Nat.mul_pow B, pow_flip _ D (2*p)] at fin
  have gd := Nat.pow_le_pow_left g D
  rw [pow_flip _ (2*p) D] at gd
  rw [pow_flip (x*v) (2*p) D] at fin
  apply le_pow_cancel (d := 2) (by decide)
  rw [← Nat.pow_mul, Nat.mul_comm p 2]
  apply Nat.le_of_mul_le_mul_right (c := ((x*v)^D)^(2*p)) _
    (Nat.pow_pos (Nat.pow_pos (Nat.mul_pos hx hv)))
  refine Nat.le_trans fin (Nat.le_trans (Nat.mul_le_mul_left _ gd) ?_)
  simp only [Nat.mul_pow, pow_flip z 2 D, ← Nat.pow_mul]
  exact Nat.le_of_eq (by ac_rfl)

theorem profile_of_grid {c : Int} (hc : c = 0 ∨ c = 1)
    (h : OrdinaryGridLower) : ProfileInput c := by
  intro m hm
  obtain ⟨N,hN⟩ := h (5*(4*m)) (by omega)
  refine ⟨N+4, ?_⟩
  intro k hk
  have size : N ≤ orderNat k c := by unfold orderNat; omega
  exact grid_to_profile hc (by omega) (hN _ size) (lifted_admissible hc k) (lifted_moment hc k)

#print axioms profile_of_grid
end QueensGrid
