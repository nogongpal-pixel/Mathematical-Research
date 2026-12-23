import MST87.Params
import MST87.Septic.Result
import MST87.QuintupleNorm

namespace MST87.Seven
open PowerSeries MST87.Septic.Certificate
noncomputable section
namespace Leading
variable {R S : Type} [CommRing R] [CommRing S]

def digit (u : R) : ℕ → ℕ → R
  | 0, _ => 0
  | n+1, v => u^n * ↑(v%4) + digit u n (v/4)

def reverseRows (u x : R) (n : ℕ) : List ℕ → R
  | [] => 0
  | v :: l => digit u n v + x * reverseRows u x n l

lemma map_digit (g : R →+* S) (u : R) (n v : ℕ) :
    g (digit u n v) = digit (g u) n v := by
  induction n generalizing v <;> simp [digit, *]

lemma map_rows (g : R →+* S) (u x : R) (n : ℕ) (l : List ℕ) :
    g (reverseRows u x n l) = reverseRows (g u) (g x) n l := by
  induction l <;> simp [reverseRows, map_digit, *]

lemma rev_digit (k u x : R) (hu : k*u=1) (n v : ℕ) :
    digit u n v = u^(n-1) * (row n v).run k x := by
  induction n generalizing v with
  | zero => simp [digit, row, Septic.Eqn.run]
  | succ n ih =>
    change _ = u^n * (↑(v%4)+k*(row n (v/4)).run k x)
    rw [digit, ih, mul_add]
    cases n with
    | zero => simp [row, Septic.Eqn.run]
    | succ n =>
      rw [Nat.add_sub_cancel, pow_succ]
      linear_combination -(u^n * (row (n+1) (v/4)).run k x) * hu

lemma rev_rows (k u x : R) (hu : k*u=1) (n : ℕ) (l : List ℕ) :
    reverseRows u x n l = u^(n-1) * (rows n l).run k x := by
  induction l with
  | nil => simp [reverseRows, rows, Septic.Eqn.run]
  | cons v vs ih =>
    change _ = u^(n-1) * ((row n v).run k x + x*(rows n vs).run k x)
    rw [reverseRows, rev_digit k _ x hu, ih]
    ring

theorem unit_rows (red : PS →+* R)
    (hU : ∀ a : PS, ¬ (2:ℤ) ∣ constantCoeff a → IsUnit (red a)) (k x : R)
    (hku : ∃ u : PS, constantCoeff u=0 ∧ k*red u=1)
    (hx : ∃ y : PS, constantCoeff y=1 ∧ red y=x) (n : ℕ) (l : List ℕ)
    (ho : reverseRows (0:ℤ) 1 n l = 1) :
    IsUnit ((rows n l).run k x) := by
  obtain ⟨u,h0,hu⟩ := hku
  obtain ⟨y,h1,rfl⟩ := hx
  have h := hU (reverseRows u y n l) (by rw [map_rows,h0,h1,ho]; decide)
  rw [map_rows, rev_rows k _ _ hu] at h
  exact isUnit_of_mul_isUnit_right h

end Leading
end
end MST87.Seven
