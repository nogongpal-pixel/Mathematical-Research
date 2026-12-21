import PPSiblings
import PPStatement
import PPShort
namespace Four.Tower.PrimePower
open Finset Centered
variable {p : ℕ} [hp : Fact p.Prime]

def rowDigit (p r : ℕ) : Kind → R p
  | .VII => (canonicalRow p .VII).value r
  | .IX => (canonicalRow p .IX).value r
  | .VIII => 4*((canonicalRow p .IX).value r + (canonicalRow p .VIII).value r)

def summand : Kind → ℕ → ℚ
  | .VII => t7
  | .VIII => t8
  | .IX => t9

theorem three_residues (h5 : 5 < p) {r : ℕ} (hr : 1 ≤ r) (j : Kind) :
    Reduced p (normalized p r (summand j)) (rowDigit p r j) := by
  have hv := (canonical_represents_all .VII h5).sum hp.out h5 hr
  have hx := (canonical_represents_all .IX h5).sum hp.out h5 hr
  have hy := (canonical_represents_all .VIII h5).sum hp.out h5 hr
  simp only [factorialRow,leftSide,sum_range_reflect] at hy
  cases j with
  | VII => simpa only [normalized,summand,rowDigit,(finite_rows _).1,positive,factorialRow,rightSide] using hv
  | IX => simpa only [normalized,summand,rowDigit,(finite_rows _).2.1,positive,factorialRow,rightSide] using hx
  | VIII =>
    simpa only [normalized,summand,rowDigit,(finite_rows _).2.2,positive,nonpos,factorialRow,rightSide,
      mul_div_assoc,add_div] using (Reduced.add hp.out hx hy).four

def Transfer (p r : ℕ) (j : Kind) : Prop :=
  Congruent p (2*r+4) (total (summand j) (p^r)) ((p:ℚ)^(2*(r-1)) * total (summand j) p)

theorem same_level_of_products (h5 : 5 < p) {r : ℕ} (hr : 1 ≤ r)
    (a : Aux p (logApprox p) (weight₀ p) (weight₁ p))
    (data : ∀ j, ProductData (Short.paramA j) (canonicalRow p j)) (j : Kind) :
    rowDigit p r j = rowDigit p 1 j := by
  have h (i:Kind) := row_tower a ((data i).localData hp.out h5) hp.out h5 hr
  cases j <;> simp only [rowDigit,h]

theorem transfer_of_same (h5 : 5 < p) {r : ℕ} (hr : 1 ≤ r) (j : Kind)
    (h : rowDigit p r j = rowDigit p 1 j) : Transfer p r j := by
  have H := three_residues h5 hr j
  rw [h] at H
  have B := normalized_four (r:=r) (q:=total (summand j) (p^r)) H (three_residues h5 (r:=1) le_rfl j)
  have hpn : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have he : (p:ℚ)^(2*r)*normalized p 1 (summand j) =
      (p:ℚ)^(2*(r-1))*total (summand j) p := by
    unfold normalized
    simp only [pow_one, mul_one]
    rw [show 2*r=2*(r-1)+2 by omega, pow_add]
    field_simp
  rw [he] at B
  exact B

theorem conclusion_of_same (h5 : 5 < p) {r : ℕ} (hr : 1 ≤ r)
    (same : ∀ j, rowDigit p r j = rowDigit p 1 j)
    (initial : Conclusion p 1 (correction p)) : Conclusion p r (correction p) := by
  have h (j : Kind) {x : R p} (H : Reduced p (normalized p 1 (summand j)) x) :
      Reduced p (normalized p r (summand j)) x := by
    have e := (three_residues h5 (r:=1) le_rfl j).unique hp.out H
    rw [←e, ←same j]
    exact three_residues h5 hr j
  exact ⟨h .VII initial.1, h .VIII initial.2.1, h .IX initial.2.2⟩

end Four.Tower.PrimePower
