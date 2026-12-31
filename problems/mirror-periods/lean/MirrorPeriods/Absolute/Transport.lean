module

public import MirrorPeriods.AdolphsonSperber

/-!
# Extension by zero along an injective exponent map
-/

@[expose] public section
noncomputable section
open MvPowerSeries Finset
open scoped Classical
namespace MirrorPeriods.AS

open MirrorPeriods.Lattice Variables Rows

variable {α : Type}

variable {f : Exp α →+ Exp α} {A B : QRing α}

def extendExp (f : Exp α →+ Exp α) (A : QRing α) : QRing α :=
  fun k => if h : ∃ l, f l = k then coeff h.choose A else 0

theorem extend_at (hf : Function.Injective f) (A : QRing α) (k : Exp α) :
    coeff (f k) (extendExp f A) = coeff k A := by
  have h : ∃ l, f l = f k := ⟨k,rfl⟩
  rw [coeff_apply,extendExp,dite_eq_left h,hf h.choose_spec,coeff_apply]

theorem extend_support {k : Exp α} (h : coeff k (extendExp f A) ≠ 0) : ∃ l, f l = k := by
  by_contra hn
  exact h (dite_eq_right hn)

theorem extend_mul (hf : Function.Injective f) (A B : QRing α) :
    extendExp f (A*B) = extendExp f A * extendExp f B := by
  refine MvPowerSeries.ext fun k => ?_
  rw [coeff_mul]
  by_cases h : ∃ l, f l = k
  · obtain ⟨l,rfl⟩ := h
    rw [extend_at hf,coeff_mul]
    refine sum_of_injOn (Prod.map f f) (hf.prodMap hf).injOn ?_ ?_ ?_
    · intro t ht
      exact mem_antidiagonal.mpr ((map_add f _ _).symm.trans
        (congrArg f (mem_antidiagonal.mp ht)))
    · intro t ht hn
      by_contra hne
      obtain ⟨x,hx⟩ := extend_support (left_ne_zero_of_mul hne)
      obtain ⟨y,hy⟩ := extend_support (right_ne_zero_of_mul hne)
      exact hn ⟨(x,y),mem_antidiagonal.mpr (hf (by rw [map_add,hx,hy,mem_antidiagonal.mp ht])),
        Prod.ext hx hy⟩
    intro t _
    simp only [Prod.map_fst,Prod.map_snd,extend_at hf]
  rw [coeff_apply,extendExp,dite_eq_right h]
  symm
  refine sum_eq_zero fun t ht => ?_
  by_contra hn
  obtain ⟨x,hx⟩ := extend_support (left_ne_zero_of_mul hn)
  obtain ⟨y,hy⟩ := extend_support (right_ne_zero_of_mul hn)
  exact h ⟨x+y,by rw [map_add,hx,hy,mem_antidiagonal.mp ht]⟩

theorem extend_one (hf : Function.Injective f) : extendExp f 1 = 1 := by
  refine MvPowerSeries.ext fun k => ?_
  by_cases h : ∃ l, f l = k
  · obtain ⟨l,rfl⟩ := h
    simp only [extend_at hf,coeff_one,hf.eq_iff' (map_zero f)]
  have hn : k ≠ 0 := fun he => h ⟨0,(map_zero _).trans he.symm⟩
  rw [coeff_apply,extendExp,dite_eq_right h,coeff_one,ite_eq_right hn]

def extendHom {f : Exp α →+ Exp α} (hf : Function.Injective f) : QRing α →+* QRing α where
  toFun := extendExp f
  map_zero' := MvPowerSeries.ext fun k => by
    rw [map_zero,coeff_apply,extendExp]
    split <;> simp
  map_one' := extend_one hf
  map_add' A B := MvPowerSeries.ext fun k => by
    simp only [map_add,coeff_apply,extendExp]
    split <;> simp
  map_mul' := extend_mul hf

theorem extend_const (hf : Function.Injective f) (A : QRing α) :
    constantCoeff (extendHom hf A) = constantCoeff A := by
  change constantCoeff (extendExp f A) = _
  simpa only [map_zero,coeff_zero_eq_constantCoeff_apply] using extend_at hf A 0

theorem extend_inv (hf : Function.Injective f) (hA : constantCoeff A = 1) :
    extendHom hf A⁻¹ = (extendHom hf A)⁻¹ := by
  rw [MvPowerSeries.eq_inv_iff_mul_eq_one (by simp [extend_const,hA])]
  rw [← map_mul,MvPowerSeries.inv_mul_cancel _ (by simp [hA]),map_one]

theorem long_exp (hA : constantCoeff A = 0) (k : Exp α) {n : ℕ} (hn : k.degree ≤ n) :
    coeff k (expSeries A) = ∑ i ∈ range (n+1), coeff k (A^i) / (i.factorial : ℚ) := by
  rw [coeff_expSeries hA]
  refine sum_subset (range_subset_range.mpr (Nat.succ_le_succ hn)) fun i _ hi => ?_
  rw [mem_range] at hi
  rw [coeff_of_lt_order (d := k) (lt_of_lt_of_le (Nat.cast_lt.mpr (by omega : k.degree < i))
    (le_order_pow_of_constantCoeff_eq_zero i hA)),zero_div]

theorem extend_coeff (hf : Function.Injective f) (A : QRing α) (k : Exp α) :
    coeff (f k) (extendHom hf A) = coeff k A := extend_at hf A k

theorem extend_out (hf : Function.Injective f) (A : QRing α) {k : Exp α} (hk : ¬∃ l, f l = k) :
    coeff k (extendHom hf A) = 0 := by
  exact by_contra fun h => hk (extend_support (f := f) (A := A) h)

theorem extend_exp (hf : Function.Injective f) (hA : constantCoeff A = 0) :
    extendHom hf (expSeries A) = expSeries (extendHom hf A) := by
  have hz : constantCoeff (extendHom hf A) = 0 := (extend_const hf A).trans hA
  refine MvPowerSeries.ext fun k => ?_
  by_cases h : ∃ l, f l = k
  · obtain ⟨l,rfl⟩ := h
    rw [extend_coeff,long_exp hA l (le_max_left _ (f l).degree),
      long_exp hz (f l) (le_max_right l.degree _)]
    simp only [← map_pow,extend_coeff]
  rw [extend_out hf _ h,coeff_expSeries hz]
  simp only [← map_pow,extend_out hf _ h,zero_div,sum_const_zero]

theorem integral_of_extension (hf : Function.Injective f) (hi : Integral (extendHom hf A)) :
    Integral A := by
  intro k
  simpa only [extend_coeff] using hi (f k)

end MirrorPeriods.AS
