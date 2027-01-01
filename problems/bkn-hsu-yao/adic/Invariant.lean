/-
Model ID: GPT-6 (exact ID unavailable)
Compact-factor invariance of the row norm and integral box on the group.
-/
import Witness
noncomputable section
namespace BKN.Five

def good (A : SL) : Prop := atMost A 0 ∧ atMost A⁻¹ 0

def K (k : G) : Prop := ‖(k.1 : F)‖ = 1 ∧ good k.2.1 ∧ good k.2.2

def bottom (A : SL) : ℝ := max ‖A 1 0‖ ‖A 1 1‖

private lemma entryBound (A B : SL) (r c : Fin 2) (a b : ℝ)
    (ha : ∀ j, ‖A r j‖ ≤ a) (hb : ∀ j, ‖B j c‖ ≤ b) :
    ‖(A * B) r c‖ ≤ a*b := by
  have h (j : Fin 2) : ‖A r j * B j c‖ ≤ a*b := by
    rw [norm_mul]
    exact mul_le_mul (ha j) (hb j) (norm_nonneg _) ((norm_nonneg _).trans (ha j))
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  exact (Padic.nonarchimedean _ _).trans (max_le (h 0) (h 1))

private lemma smallEntry {k : SL} (hk : atMost k 0) (i j : Fin 2) : ‖k i j‖ ≤ 1 :=
  by simpa only [pow_zero] using hk i j

private lemma bottom_le (A k : SL) (h : atMost k 0) : bottom (A*k) ≤ bottom A := by
  have ha : ∀ j, ‖A 1 j‖ ≤ bottom A := by
    rw [Fin.forall_fin_two]
    exact ⟨le_max_left _ _, le_max_right _ _⟩
  have hb (c : Fin 2) : ‖(A*k) 1 c‖ ≤ bottom A :=
    (entryBound A k 1 c (bottom A) 1 ha (fun j => smallEntry h j c)).trans (mul_one _).le
  exact max_le (hb 0) (hb 1)

lemma bottom_right (A k : SL) (h : good k) : bottom (A*k) = bottom A :=
  le_antisymm (bottom_le A k h.1)
    (by simpa only [mul_inv_cancel_right] using bottom_le (A*k) k⁻¹ h.2)

private lemma move_left {k : SL} (h : atMost k 0) {A : SL} {i : ℕ} (hA : atMost A i) :
    atMost (k*A) i := fun r c =>
  (entryBound k A r c 1 (5^i) (smallEntry h r) (fun j => hA j c)).trans (one_mul _).le

private lemma move_right {k : SL} (h : atMost k 0) {A : SL} {i : ℕ} (hA : atMost A i) :
    atMost (A*k) i := fun r c =>
  (entryBound A k r c (5^i) 1 (hA r) (fun j => smallEntry h j c)).trans (mul_one _).le

lemma atMost_left {k : SL} (h : good k) (A : SL) (i : ℕ) :
    atMost (k*A) i ↔ atMost A i :=
  ⟨fun H => by simpa only [inv_mul_cancel_left] using move_left h.2 H, move_left h.1⟩

lemma atMost_right {k : SL} (h : good k) (A : SL) (i : ℕ) :
    atMost (A*k) i ↔ atMost A i :=
  ⟨fun H => by simpa only [mul_inv_cancel_right] using move_right h.2 H, move_right h.1⟩

lemma box_iff_nat (g : G) :
    project g ∈ integralBox ↔
      ∃ d : ℕ, ‖(g.1 : F)‖ = ((5 : ℝ)^d)⁻¹ ∧
        ∃ i j : ℕ, 2*i+j ≤ 2*d ∧ atMost g.2.1 i ∧ atMost g.2.2 j := by
  rcases g with ⟨z,A,B⟩
  constructor
  · intro hg
    have hz := (integralBox_iff z A B).mp hg |>.1
    have hn := (Padic.norm_le_one_iff_val_nonneg (z : F)).mp hz
    have he : ‖(z : F)‖ = ((5 : ℝ)^(z : F).valuation.toNat)⁻¹ := by
      rw [← zpow_natCast, Int.toNat_of_nonneg hn, ← zpow_neg]
      simpa only [Nat.cast_ofNat] using Padic.norm_eq_zpow_neg_valuation z.ne_zero
    exact ⟨_, he, (boxCriterion _ z he A B).mp hg⟩
  · rintro ⟨d,hz,h⟩
    exact (boxCriterion d z hz A B).mpr h

lemma box_left (g k : G) (h : K k) :
    project (k*g) ∈ integralBox ↔ project g ∈ integralBox := by
  simp only [box_iff_nat, Prod.fst_mul, Prod.snd_mul, Units.val_mul, norm_mul, h.1,
    one_mul, atMost_left h.2.1, atMost_left h.2.2]

lemma box_right (g k : G) (h : K k) :
    project (g*k) ∈ integralBox ↔ project g ∈ integralBox := by
  simp only [box_iff_nat, Prod.fst_mul, Prod.snd_mul, Units.val_mul, norm_mul, h.1,
    mul_one, atMost_right h.2.1, atMost_right h.2.2]

end BKN.Five
#print axioms BKN.Five.bottom_right
#print axioms BKN.Five.box_left
#print axioms BKN.Five.box_right
