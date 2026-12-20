import DK.Defs

/-! Coefficientwise nonnegativity and inversion of finite products. -/
noncomputable section
namespace DK
open PowerSeries Finset
variable {f g : R}

theorem Pos.add (hf : Pos f) (hg : Pos g) : Pos (f+g) :=
  fun d => (add_nonneg (hf d) (hg d)).trans_eq (map_add (coeff d) f g).symm

theorem Pos.mul (hf : Pos f) (hg : Pos g) : Pos (f*g) :=
  fun d => (coeff_mul d f g).symm ▸
    sum_nonneg (fun ij _ => mul_nonneg (hf ij.1) (hg ij.2))

theorem pos_one : Pos 1 :=
  fun d => (coeff_one (R := ℤ) d).symm ▸ ite_nonneg zero_le_one le_rfl

theorem pos_zero : Pos 0 :=
  fun d => (map_zero (coeff (R := ℤ) d)).ge

theorem pos_q : Pos q :=
  fun d => (coeff_X (R := ℤ) d).symm ▸ ite_nonneg zero_le_one le_rfl

theorem pos_pow (k : ℕ) : Pos (q^k) :=
  fun d => (coeff_X_pow (R := ℤ) d k).symm ▸ ite_nonneg zero_le_one le_rfl

theorem geom_cancel {a : ℕ} (ha : 0 < a) : (1-q^a) * geom a = 1 :=
  mul_invOfUnit _ _ (by simp [q,ha.ne'])

theorem pos_geom {a : ℕ} (ha : 0 < a) : Pos (geom a) := by
  have he := geom_cancel ha
  rw [sub_mul, one_mul, sub_eq_iff_eq_add] at he
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rw [he, map_add, coeff_X_pow_mul']
    refine add_nonneg (pos_one d) ?_
    split
    · exact ih _ (Nat.sub_lt (ha.trans_le ‹a ≤ d›) ha)
    · exact le_rfl

private theorem pos_prod {w : ℕ → R} (hw : ∀ k, Pos (w k)) (l : ℕ) :
    Pos (∏ k ∈ range l, w k) :=
  Nat.rec (motive := fun l => Pos (∏ k ∈ range l, w k))
    (Eq.mpr (congrArg Pos (prod_range_zero w)) pos_one)
    (fun k hk => Eq.mpr (congrArg Pos (prod_range_succ w k)) (hk.mul (hw k))) l

theorem pos_recip {a : ℕ} (ha : 0 < a) (l : ℕ) : Pos (recip a l) :=
  pos_prod (w := fun i => geom (a+i)) (fun i => pos_geom (Nat.add_pos_left ha i)) l

theorem pos_plus (a l : ℕ) : Pos (plus a l) :=
  pos_prod (w := fun i => 1 + q^(a+i)) (fun i => pos_one.add (pos_pow (a+i))) l

theorem minus_cancel {a : ℕ} (ha : 0 < a) (l : ℕ) : minus a l * recip a l = 1 := by
  rw [minus, recip, ← prod_mul_distrib]
  exact prod_eq_one fun i _ => geom_cancel (Nat.add_pos_left ha i)

end DK
end
