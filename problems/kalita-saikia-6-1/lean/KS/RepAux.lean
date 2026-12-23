import KS.Basic

namespace KS.Quad

lemma sq8 (x : ℤ) : (x%2 = 1 ∧ x^2 % 8 = 1) ∨
    (x%2 = 0 ∧ (x^2 % 8 = 0 ∨ x^2 % 8 = 4)) := by
  rw [_root_.sq, Int.mul_emod]
  have h : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨ x % 8 = 4 ∨
      x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7 := by omega
  rcases h with h|h|h|h|h|h|h|h <;> rw [h] <;> omega

lemma norm2 {x y z : ℤ} (h : (x^2 + 2*y*z)%8=3) :
    x%2=1 ∧ y%2=1 ∧ z%2=1 ∧ y≠2*x+z := by
  have h1 := sq8 x
  rw [mul_assoc] at h
  have h2 : (y*z)%4=1 := by omega
  rw [Int.mul_emod] at h2
  have e : y%4=0 ∨ y%4=1 ∨ y%4=2 ∨ y%4=3 := by omega
  rcases e with e|e|e|e <;> rw [e] at h2 <;> omega

lemma norm4 {x y z : ℤ} (h : (x^2 + 4*y*z)%8=5) :
    x%2=1 ∧ y≠x+z := by
  have h1 := sq8 x
  constructor
  · rw [mul_assoc] at h
    omega
  · rintro rfl
    rw [show x^2+4*(x+z)*z=(x+2*z)^2 by ring] at h
    have := sq8 (x+2*z)
    omega
end KS.Quad
