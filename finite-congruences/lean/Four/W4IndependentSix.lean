import Four.W4IndependentRank
import Four.W4IndependentSixData

/-! # Equivalence with the six projected operator rows

After imposing the ordinary rows, the six projected operator equations
are equivalent to adjoining the three displayed identities. This checks
the rank for both presentations, over any field in which 2 and 3 are units.
-/
noncomputable section
namespace Four.WeightFour.Projection
open LinearMap Module
variable {K : Type*} [Field K]

def Operators (v : ℕ → K) : Prop := ∀ r ∈ operatorRows, evalRow v r = 0

private def combine (A B C D E : K) (t : ℤ × ℤ × ℤ × ℤ × ℤ) : K :=
  A*t.1 + B*t.2.1 + C*t.2.2.1 + D*t.2.2.2.1 + E*t.2.2.2.2

private theorem operators_model (A B C D E : K) :
    Operators (model A B C D E) ↔
    (A*(-8) + B*(-24) + C*(-8) + D*(-64) + E*(-192) = 0 ∧
     D*(-384) + E*(-128) = 0 ∧
     D*(-192) + E*(-64) = 0 ∧
     A*(-32) + B*192 + D*(-256) + E*(-512) = 0) := by
  have h : evalRow (model A B C D E) = combine A B C D E ∘ tests := by
    funext r
    unfold model
    simp only [Function.comp_apply, combine, tests, evalRow_add, evalRow_mul, evalRow_cast]
  change (∀ r ∈ operatorRows, evalRow (model A B C D E) r = 0) ↔ _
  rw [← List.forall_mem_map (f := evalRow (model A B C D E)) (P := fun z => z = 0),
    h, ← List.map_map, operator_values]
  simp [combine]
  exact fun _ h _ _ => h

private theorem equivalent_model (h2 : (2:K) ≠ 0) (h3 : (3:K) ≠ 0) (A B C D E : K) :
    Operators (model A B C D E) ↔ Extra (model A B C D E) := by
  have h8 : (8 : K) ≠ 0 := by
    rw [show (8:K) = 2^3 by norm_num]
    exact pow_ne_zero _ h2
  have h9 : (9 : K) ≠ 0 := by
    rw [show (9:K) = 3^2 by norm_num]
    exact pow_ne_zero _ h3
  have h16 : (16 : K) ≠ 0 := by
    rw [show (16:K) = 2^4 by norm_num]
    exact pow_ne_zero _ h2
  rw [operators_model, Extra, model232, model240, model167, model192, model165]
  constructor
  · rintro ⟨s,t,_,u⟩
    refine ⟨(mul_eq_zero_iff_left h16).mp ?_, (mul_eq_zero_iff_left h8).mp ?_,
      (mul_eq_zero_iff_left h2).mp ?_⟩
    · linear_combination 3*t
    · linear_combination -4*s + u
    · linear_combination 10*s + 3*t + 2*u
  · rintro ⟨s,t,u⟩
    refine ⟨(mul_eq_zero_iff_left h9).mp ?_, (mul_eq_zero_iff_left h3).mp ?_,
      (mul_eq_zero_iff_left h3).mp ?_, (mul_eq_zero_iff_left h9).mp ?_⟩
    · linear_combination -8*s - 8*t + u
    · linear_combination 16*s
    · linear_combination 8*s
    · linear_combination -32*s + 40*t + 4*u

/-- For every formal solution to the elementary rows, the two augmentations
have exactly the same solutions. -/
theorem operators_iff (h2 : (2:K) ≠ 0) (h3 : (3:K) ≠ 0) {x : ℕ → K} (hx : Holds x) :
    Operators x ↔ Extra x := by
  have h16 : (16 : K) ≠ 0 := by
    rw [show (16:K) = 2^4 by norm_num]
    exact pow_ne_zero _ h2
  let y := model (x 187) (x 190) (x 192) (x 239 / 16) (x 240 / 16)
  have hz : ∀ i ∈ Finset.Icc 1 240, x i - y i = 0 :=
    pivots_determined h2 h3 (holds_sub hx (holds_model _ _ _ _ _))
      (by simp only [y, model187, sub_self]) (by simp only [y, model190, sub_self])
      (by simp only [y, model192, sub_self])
      (by simp only [y, model239, mul_div_cancel₀ _ h16, sub_self])
      (by simp only [y, model240, mul_div_cancel₀ _ h16, sub_self])
  have hy : ∀ i ∈ Finset.Icc 1 240, x i = y i := fun i hi => sub_eq_zero.mp (hz i hi)
  have ho : Operators x ↔ Operators y := by
    unfold Operators
    apply forall_congr'
    intro r
    apply forall_congr'
    intro hr
    rw [evalRow_congr (v := x) (w := y) (r := r)
      (fun t ht => hy t.1 (Finset.mem_Icc.mpr (operator_bounds hr ht)))]
  rw [ho, Extra, hy 232 (by decide), hy 240 (by decide), hy 167 (by decide),
    hy 192 (by decide), hy 165 (by decide)]
  exact equivalent_model h2 h3 _ _ _ _ _

abbrev OperatorRow := {r : Row // r ∈ operatorRows}

def systemSix (K : Type*) [Field K] (m : ℕ) :
    (Fin m → K) →ₗ[K] ((Equation → K) × (OperatorRow → K)) where
  toFun x := (fun r => evalRow (col x) r.1, fun r => evalRow (col x) r.1)
  map_add' x y := by simp only [col_add, evalRow_add]; rfl
  map_smul' a x := by simp only [col_smul, evalRow_mul, RingHom.id_apply]; rfl

theorem systemSix_ker (h2 : (2:K) ≠ 0) (h3 : (3:K) ≠ 0) (m : ℕ) :
    ker (systemSix K m) = ker (system K m true) := by
  ext x
  have h : x ∈ ker (systemSix K m) ↔ Holds (col x) ∧ Operators (col x) := by
    simp [mem_ker, systemSix, Equation, OperatorRow, Holds, Operators, funext_iff]
  rw [h, system_ker]
  exact and_congr_right (fun hx => (operators_iff h2 h3 hx).trans (imp_iff_right rfl).symm)

def sixRank (K : Type*) [Field K] (m : ℕ) := finrank K (range (systemSix K m))

theorem sixRank_eq (h2 : (2:K) ≠ 0) (h3 : (3:K) ≠ 0) (m : ℕ) :
    sixRank K m = systemRank K m true := by
  have h := (systemSix K m).finrank_range_add_finrank_ker
  rw [systemSix_ker h2 h3, finrank_pi, Fintype.card_fin] at h
  exact Nat.add_right_cancel (h.trans (rank_plus_nullity K m true).symm)

/-- The projected parts of the paper's rank table, with the six extra rows.
Both the rational ranks and the uniform prime-field ranks follow. -/
theorem operator_ranks (h2 : (2:K) ≠ 0) (h3 : (3:K) ≠ 0) :
    sixRank K 240 = 238 ∧ sixRank K 192 = 191 ∧ sixRank K 240 - sixRank K 192 = 47 := by
  obtain ⟨_,b,_,d,_,f⟩ := projected_ranks h2 h3
  rw [sixRank_eq h2 h3, sixRank_eq h2 h3]
  exact ⟨b,d,f⟩

theorem operator_ranks_rat :
    sixRank ℚ 240 = 238 ∧ sixRank ℚ 192 = 191 ∧ sixRank ℚ 240 - sixRank ℚ 192 = 47 :=
  operator_ranks (by norm_num) (by norm_num)

theorem operator_ranks_prime {p : ℕ} [Fact p.Prime] (hp : 5 < p) :
    sixRank (ZMod p) 240 = 238 ∧ sixRank (ZMod p) 192 = 191 ∧
    sixRank (ZMod p) 240 - sixRank (ZMod p) 192 = 47 := by
  have nz : ∀ n : ℕ, 0 < n → n < p → (n : ZMod p) ≠ 0 := fun n hn hnp =>
    fun hnz => Nat.not_dvd_of_pos_of_lt hn hnp ((ZMod.natCast_eq_zero_iff n p).mp hnz)
  exact operator_ranks (by simpa using nz 2 (by decide) (by omega))
    (by simpa using nz 3 (by decide) (by omega))

end Four.WeightFour.Projection
end
