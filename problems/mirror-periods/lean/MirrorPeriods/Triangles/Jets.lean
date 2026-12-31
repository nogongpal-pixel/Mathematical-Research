module

public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# A local obstruction from polynomial jets
-/

@[expose] public section
namespace MirrorPeriods.Triangles

open Polynomial

variable {K : Type*} [CommRing K] [IsDomain K] {p : K[X]} {d n : ℕ}


theorem twice_choose (K : Type*) [CommRing K] (d : ℕ) :
    2*(d.choose 2 : K) = (d:K)*((d:K)-1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show d.succ.choose 2 = d.choose 1 + d.choose 2 from Nat.choose_succ_succ d 1,
      Nat.choose_one_right, Nat.cast_add, Nat.cast_succ]
    linear_combination ih

theorem take_out (hd : (X+1)^d ∣ p) (hn : p.natDegree ≤ d+n) :
    ∃ r : K[X], p = (X+1)^d * r ∧ r.natDegree ≤ n := by
  obtain ⟨r,rfl⟩ := hd
  refine ⟨r,rfl,?_⟩
  by_cases hr : r = 0
  · simp [hr]
  have he : (X+(1 : K[X])).natDegree = 1 := by simpa only [map_one] using natDegree_X_add_C (1 : K)
  have hx : (X+(1 : K[X])) ≠ 0 := by intro h; simp [h] at he
  rw [natDegree_mul (pow_ne_zero _ hx) hr, natDegree_pow,he,mul_one] at hn
  omega

theorem on_edge (hd : (X+1)^d ∣ p) (hn : p.natDegree ≤ d) (i : ℕ) :
    p.coeff i = d.choose i * p.coeff 0 := by
  obtain ⟨r,rfl,hr⟩ := take_out (n := 0) hd hn
  rw [eq_C_of_natDegree_le_zero hr]
  simp [coeff_mul_C,coeff_X_add_one_pow]

theorem col_one (hd : (X+1)^1 ∣ p) (hn : p.natDegree ≤ 3) :
    p.coeff 0 - p.coeff 1 + p.coeff 2 - p.coeff 3 = 0 := by
  obtain ⟨r,rfl,hr⟩ := take_out (n := 2) hd hn
  have he := coeff_eq_zero_of_natDegree_lt (show r.natDegree < 3 from Nat.lt_succ_iff.mpr hr)
  rw [pow_one, mul_comm, mul_add, mul_one]
  simp only [coeff_add,coeff_mul_X_zero,coeff_mul_X,he]
  ring

theorem col_two (hd : (X+1)^2 ∣ p) (hn : p.natDegree ≤ 3) :
    p.coeff 0 - p.coeff 1 + p.coeff 2 - p.coeff 3 = 0 ∧
    p.coeff 1 - 2*p.coeff 2 + 3*p.coeff 3 = 0 := by
  obtain ⟨r,rfl,hr⟩ := take_out (n := 1) hd hn
  have he := coeff_eq_zero_of_natDegree_lt (show r.natDegree < 2 from Nat.lt_succ_iff.mpr hr)
  have hf := coeff_eq_zero_of_natDegree_lt (show r.natDegree < 3 by omega)
  rw [pow_two, mul_comm, ← mul_assoc, mul_add, mul_one]
  rw [mul_add r, mul_one]
  simp only [coeff_add,coeff_mul_X_zero,coeff_mul_X,he,hf]
  constructor <;> ring


omit [IsDomain K] in
theorem even_edge (t : ℕ) :
    ((4*t+5).choose 2 : K) = (4*(t:K)+5)*(2*t+2) := by
  have he := twice_choose ℤ (4*t+5)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at he
  have he' : ((4*t+5).choose 2 : ℤ) = (4*(t:ℤ)+5)*(2*t+2) := by
    apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
    linear_combination he
  simpa only [Int.cast_natCast,Int.cast_mul,Int.cast_add,Int.cast_ofNat] using
    congrArg (Int.cast : ℤ → K) he'

theorem row_jet (hd : (X+1)^d ∣ p) (hn : p.natDegree ≤ d+1)
    (z : K) (h : p.coeff 0 = 2*z) :
    p.coeff 2 = d * (p.coeff 1 - ((d:K)+1) * z) := by
  obtain ⟨r,rfl,hr⟩ := take_out hd hn
  simp only [mul_coeff_zero,coeff_X_add_one_pow,Nat.choose_zero_right,Nat.cast_one,one_mul] at h
  rw [eq_X_add_C_of_natDegree_le_one hr, mul_add, ← mul_assoc]
  simp only [coeff_add,coeff_mul_X,coeff_mul_C,coeff_X_add_one_pow,
    Nat.choose_one_right, Nat.choose_zero_right, Nat.cast_one, h]
  linear_combination z * twice_choose K d

omit [IsDomain K] in
theorem jet_identity (t c x u v w p q r s : K)
    (e : x = (4*t+5)*c)
    (h₀ : p = (4*t+5)*(2*t+2)*c)
    (h₁ : q = (3*t+2)*(u - (3*t+3)*(2*c)))
    (h₂ : r = (2*t+1)*(v - (2*t+2)*(3*c)))
    (h₃ : s = t*(w - (t+1)*(2*c)))
    (a₁ : x-u+v-w = 0) (b₁ : u-2*v+3*w = 0) (a₂ : p-q+r-s = 0) :
    c = 0 := by
  linear_combination a₂ - h₀ + h₁ - h₂ + h₃ - (4*t+3)*a₁ - (t+1)*b₁ + (4*t+3)*e

theorem no_corner (t : ℕ) (R S : ℕ → K[X])
    (link : ∀ i j, (S j).coeff i = (R i).coeff j)
    (d₀ : (X+1)^(4*t+5) ∣ R 0) (n₀ : (R 0).natDegree ≤ 4*t+5)
    (d₁ : (X+1)^(3*t+2) ∣ R 1) (n₁ : (R 1).natDegree ≤ 3*t+2+1)
    (d₂ : (X+1)^(2*t+1) ∣ R 2) (n₂ : (R 2).natDegree ≤ 2*t+1+1)
    (d₃ : (X+1)^t ∣ R 3) (n₃ : (R 3).natDegree ≤ t+1)
    (e₀ : (X+1)^4 ∣ S 0) (m₀ : (S 0).natDegree ≤ 4)
    (e₁ : (X+1)^2 ∣ S 1) (m₁ : (S 1).natDegree ≤ 3)
    (e₂ : (X+1)^1 ∣ S 2) (m₂ : (S 2).natDegree ≤ 3) : (R 0).coeff 0 = 0 := by
  have ea := on_edge d₀ n₀ 1
  have eb := on_edge e₀ m₀ 1
  have ec := on_edge e₀ m₀ 2
  have ed := on_edge e₀ m₀ 3
  simp only [link, Nat.choose_one_right, show Nat.choose 4 2 = 6 by decide,
    show Nat.choose 4 3 = 4 by decide,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at ea eb ec ed
  have h₀ := on_edge d₀ n₀ 2
  rw [even_edge] at h₀
  have h₁ := row_jet d₁ n₁ (2*(R 0).coeff 0) (by rw [eb]; ring)
  have h₂ := row_jet d₂ n₂ (3*(R 0).coeff 0) (by rw [ec]; ring)
  have h₃ := row_jet d₃ n₃ (2*(R 0).coeff 0) (by rw [ed]; ring)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    add_assoc, show (2:K)+1 = 3 by ring, show (1:K)+1 = 2 by ring] at h₁ h₂
  obtain ⟨a₁,b₁⟩ := col_two e₁ m₁
  have a₂ := col_one e₂ m₂
  simp only [link] at a₁ b₁ a₂
  exact jet_identity _ _ _ _ _ _ _ _ _ _ ea h₀ h₁ h₂ h₃ a₁ b₁ a₂

end MirrorPeriods.Triangles
