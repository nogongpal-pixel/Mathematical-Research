import TowerVal
import PPResidues

/-! Centered rows of rational factorials reduced modulo p^4. -/
noncomputable section
namespace Four.Tower.PrimePower
open Centered Orders
variable {p : ℕ} [hp : Fact p.Prime]

/-- Numerator/denominator reduction of the center and its two normalized halves. -/
def canonicalRow (p : ℕ) (j : Kind) : Row p where
  center r := let m := half p r
              rationalResidue p (entry j m m / (p:ℚ)^(2*r))
  pos r s := let m := half p r
             rationalResidue p (entry j m (m+s) / entry j m m)
  neg r s := let m := half p r
             if s = 0 then 0 else rationalResidue p (entry j m (m-s) / entry j m m)

omit hp in
theorem canonical_origin (j : Kind) (r : ℕ) :
    (canonicalRow p j).pos r 0 = 1 ∧ (canonicalRow p j).neg r 0 = 0 := by
  simp [canonicalRow, entry_ne j _ _ (show half p r ≤ 2*half p r by omega), rationalResidue]

theorem canonical_length (h5 : 5 < p) (r : ℕ) : 2*half p r+1=p^r := by
  have ho := Nat.odd_iff.mp ((hp.out.odd_of_ne_two (by omega)).pow (n:=r))
  unfold half
  omega

private theorem bound (h5 : 5 < p) {r s : ℕ} (hs : 0 < s) (hle : s ≤ half p r) :
    s.factorization p + carries p s < r :=
  carry_bounds hp.out hs (r:=r) (by have := canonical_length h5 r; omega)

/-- Divisibility estimates in ScaledData for the concrete residues, with no row assumptions. -/
theorem canonical_orders (j : Kind) {r s : ℕ} (h5 : 5 < p) (hs : 0<s) (hle : s ≤ half p r) :
    (p:R p)^(r-s.factorization p + 2*carries p s) ∣ (canonicalRow p j).pos r s ∧
    (p:R p)^(3*(r-s.factorization p)-2*carries p s) ∣ (canonicalRow p j).neg r s := by
  have hc := bound h5 hs hle
  dsimp [canonicalRow]
  rw [if_neg hs.ne']
  obtain ⟨hv,hw⟩ := centered_orders j h5 hs hle
  have hC := entry_ne j (half p r) (half p r) (by omega)
  constructor
  · apply reduce_order (div_ne_zero (entry_ne j _ _ (by omega)) hC)
    omega
  · apply reduce_order (div_ne_zero (entry_ne j _ _ (by omega)) hC)
    omega

theorem reduced_nonnegative {q : ℚ} {u : R p} (h : Reduced p q u) :
    0 ≤ padicValRat p q := by
  obtain ⟨n,d,hd,hr,_⟩ := h
  by_cases hq : q = 0
  · simp [hq]
  have hd' : (d:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hd (h ▸ dvd_zero _))
  apply_fun padicValRat p at hr
  rw [padicValRat.mul hq hd', padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hd, Nat.cast_zero,
    add_zero, padicValRat.of_int] at hr
  rw [hr]
  exact Int.natCast_nonneg _

def factorialRow : Kind → ℕ → ℕ → ℚ
  | .VII => rightSide (V L₀)
  | .IX => rightSide (X K₀)
  | .VIII => leftSide (X D₀)

theorem canonical_represents (j : Kind) (h5 : 5 < p)
    (centers : ∀ r, 1 ≤ r → ∃ u, Reduced p
      (entry j (half p r) (half p r) / (p:ℚ)^(2*r)) u) :
    Represents (factorialRow j) (canonicalRow p j) := by
  intro r hr s hle
  let m := half p r
  change s ≤ m at hle
  have hlen : 2*m+1=p^r := canonical_length h5 r
  have id (k : ℕ) : factorialRow j (p^r) k = entry j m k := by
    rw [← hlen]
    cases j <;> rfl
  obtain ⟨u,hu⟩ := centers r hr
  have hcen := reduce_nonneg (reduced_nonnegative hu)
  have hc := entry_ne j m m (by omega)
  have integral (k : ℕ) (hk : k ≤ 2*m) : 0 ≤ padicValRat p (entry j m k / entry j m m) := by
    by_cases h : k=m
    · simp [h, hc]
    exact le_trans (by decide : (0:ℤ) ≤ 1) (entry_off_order j h5 hlen hk h)
  have red (k : ℕ) (hk : k ≤ 2*m) :
      Reduced p (entry j m k / (p:ℚ)^(2*r)) ((canonicalRow p j).center r *
        rationalResidue p (entry j m k / entry j m m)) := by
    have e := reduced_mul hcen (reduce_nonneg (integral k hk))
    convert e using 1
    change _ = entry j m m / (p:ℚ)^(2*r) * (entry j m k / entry j m m)
    field_simp
  rw [id, id]
  refine ⟨red _ (by omega), ?_⟩
  by_cases hs : s = 0
  · rw [if_pos hs]
    subst s
    simp only [canonical_origin, mul_zero, zero_div]
    exact ⟨0,1,hp.out.not_dvd_one,by simp,by simp⟩
  · rw [if_neg hs]
    simpa only [canonicalRow, if_neg hs] using red (m-s) (by omega)
end Four.Tower.PrimePower
