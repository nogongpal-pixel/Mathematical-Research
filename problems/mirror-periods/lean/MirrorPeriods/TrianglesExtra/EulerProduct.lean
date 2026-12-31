module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.PSeries
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# An exponential majorant for finite products over all part sizes
-/

@[expose] public section
noncomputable section
open Finset Real
namespace MirrorPeriods.Triangles.Bounds

variable {s : ℝ} {a M : ℕ}

def boltz (s : ℝ) (i : ℕ) := exp (-(s*(i+1)))

theorem boltz_lt (hs : 0 < s) (i : ℕ) : boltz s i < 1 := by
  rw [boltz, exp_lt_one_iff, neg_neg_iff_pos]
  positivity

theorem geometric (hs : 0 < s) (a : ℕ) :
    (∑ i ∈ range a, boltz s i) ≤ s⁻¹ := by
  have ht := hasSum_geometric_of_lt_one (exp_pos (-s)).le (exp_lt_one_iff.mpr (neg_neg_of_pos hs))
  have hg := sum_le_hasSum (range a) (fun i _ => mul_nonneg (pow_nonneg (exp_pos (-s)).le i) (exp_pos (-s)).le) (ht.mul_right (exp (-s)))
  have he (i : ℕ) : boltz s i = exp (-s)^i * exp (-s) := by
    rw [boltz, ← pow_succ, ← exp_nat_mul, Nat.cast_succ]
    congr 1
    ring
  simp_rw [he]
  refine hg.trans ?_
  have h : exp (-s) < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos hs)
  have hpos := sub_pos.mpr h
  have hh := add_one_le_exp s
  rw [inv_mul_le_iff₀ hpos, ← div_eq_mul_inv, le_div_iff₀ hs]
  rw [exp_neg]
  have hp := exp_pos s
  field_simp
  linarith

def zetaTwo : ℝ := ∑' k : ℕ, (((k:ℝ)+1)^2)⁻¹

theorem zetaTwo_nonneg : 0 ≤ zetaTwo := by
  exact tsum_nonneg fun _ => by positivity

theorem zetaTwo_hasSum : HasSum (fun k : ℕ => (((k:ℝ)+1)^2)⁻¹) zetaTwo := by
  have ht := (summable_nat_add_iff (f := fun n : ℕ => ((n:ℝ)^2)⁻¹) 1).mpr
    (summable_nat_pow_inv.mpr (by decide))
  simp only [Nat.cast_add, Nat.cast_one] at ht
  exact ht.hasSum

theorem row_bound (hs : 0 < s) (a k : ℕ) :
    (∑ i ∈ range a, boltz s i^(k+1) / (k+1:ℝ)) ≤ (((k:ℝ)+1)^2)⁻¹ * s⁻¹ := by
  have hp : 0 < (k:ℝ)+1 := by positivity
  have he (i : ℕ) : boltz s i^(k+1) = boltz ((k+1)*s) i := by
    rw [boltz, ← exp_nat_mul, Nat.cast_succ, boltz]
    congr 1
    ring
  simp_rw [he]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right (geometric (mul_pos hp hs) a) (inv_nonneg.mpr hp.le)).trans_eq ?_
  rw [sq, mul_inv, mul_inv, mul_right_comm]

theorem log_product_bound (hs : 0 < s) (a : ℕ) :
    (∑ i ∈ range a, -log (1 - boltz s i)) ≤ zetaTwo * s⁻¹ := by
  refine hasSum_le (row_bound hs a) ?_ (zetaTwo_hasSum.mul_right _)
  apply hasSum_sum
  intro i _
  apply hasSum_pow_div_log_of_abs_lt_one
  rw [abs_of_pos (show 0 < boltz s i from exp_pos _)]
  exact boltz_lt hs i

theorem product_bound (hs : 0 < s) (a : ℕ) :
    (∏ i : Fin a, (1 - boltz s i)⁻¹) ≤ exp (zetaTwo * s⁻¹) := by
  refine le_trans ?_ (exp_le_exp.mpr (log_product_bound hs a))
  rw [← Fin.sum_univ_eq_sum_range, exp_sum]
  apply le_of_eq
  apply prod_congr rfl
  intro i _
  rw [exp_neg, exp_log (sub_pos.mpr (boltz_lt hs i))]

abbrev Packet (a M : ℕ) := Fin a → Fin M

def weight (x : Packet a M) := ∑ i : Fin a, (i.val+1) * (x i).val

theorem packet_sum (hs : 0 < s) (a M : ℕ) :
    (∑ x : Packet a M, exp (-s * weight x)) ≤ exp (zetaTwo * s⁻¹) := by
  let f := fun i : Fin a => fun k : Fin M => boltz s i ^ k.val
  have he (x : Packet a M) : exp (-s * weight x) = ∏ i, f i (x i) := by
    simp only [weight, Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_sum, exp_sum]
    apply prod_congr rfl
    intro i _
    dsimp [f, boltz]
    rw [← exp_nat_mul]
    congr 1
    ring
  simp_rw [he]
  rw [← Fintype.prod_sum f]
  refine le_trans ?_ (product_bound hs a)
  apply prod_le_prod₀
  · exact fun i _ => sum_nonneg fun k _ => pow_nonneg (exp_pos _).le _
  intro i _
  dsimp [f]
  rw [Fin.sum_univ_eq_sum_range]
  exact sum_le_hasSum _ (fun k _ => pow_nonneg (exp_pos _).le k)
    (hasSum_geometric_of_lt_one (exp_pos _).le (boltz_lt hs i))

abbrev Triple (a M : ℕ) := Packet a M × Packet a M × Packet a M

def mass (x : Triple a M) := weight x.1 + weight x.2.1 + weight x.2.2

theorem triple_sum (hs : 0 < s) (a M : ℕ) :
    (∑ x : Triple a M, exp (-s * mass x)) ≤ exp (3*zetaTwo * s⁻¹) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, mass, Nat.cast_add, mul_add, exp_add]
  simp_rw [← mul_sum, ← sum_mul, ← mul_sum, ← sum_mul]
  rw [show 3*zetaTwo * s⁻¹ = zetaTwo * s⁻¹ + zetaTwo * s⁻¹ + zetaTwo * s⁻¹ by ring,
    exp_add, exp_add]
  have h := packet_sum hs a M
  have hp : 0 ≤ ∑ x : Packet a M, exp (-s * weight x) := sum_nonneg fun _ _ => (exp_pos _).le
  exact mul_le_mul (mul_le_mul h h hp (exp_pos _).le) h hp (mul_nonneg (exp_pos _).le (exp_pos _).le)

theorem injection_bound {α : Type*} [Fintype α] {n : ℕ} (e : α → Triple a M)
    (hi : Function.Injective e) (he : ∀ x, mass (e x) ≤ 3*n) (hn : 0 < n) :
    (Fintype.card α : ℝ) ≤ exp ((3+3*zetaTwo) * √(n:ℝ)) := by
  classical
  have hp : 0 < √(n:ℝ) := by positivity
  let s := (√(n:ℝ))⁻¹
  have hs : 0 < s := inv_pos.mpr hp
  have hb : (∑ _x : α, exp (-s * (3*n))) ≤ ∑ x : Triple a M, exp (-s * mass x) := by
    refine sum_le_sum_of_injOn e hi.injOn (subset_univ _) ?_ (fun _ _ _ => (exp_pos _).le)
    intro i _
    apply exp_le_exp.mpr
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hs.le)
    exact_mod_cast he i
  simp only [sum_const, card_univ, nsmul_eq_mul] at hb
  have h := hb.trans (triple_sum hs a M)
  rw [← le_div_iff₀ (exp_pos _), ← exp_sub] at h
  refine h.trans_eq ?_
  congr 1
  dsimp [s]
  rw [inv_inv]
  field_simp
  nlinarith [sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]

end MirrorPeriods.Triangles.Bounds
