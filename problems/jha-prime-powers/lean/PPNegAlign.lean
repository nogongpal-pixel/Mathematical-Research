import PPCanonical
import PPCenterUnit
import PPFacts
import PPBlockUnit

noncomputable section
namespace Four.Tower.PrimePower
open Centered Orders Centre Finset
variable {p : ℕ} [hp : Fact p.Prime]

private lemma height_at (r : ℕ) (h5 : 5 < p) : height (half p r) = (p:ℚ)^r/2 := by
  have hh : 2*((half p r : ℕ):ℚ)+1=(p:ℚ)^r := by exact_mod_cast canonical_length h5 r
  unfold height
  linarith

omit hp in
private lemma unitAtSmall {a : ℕ} (ha : 0 < a) (hap : a < p) : UnitAt p (a:ℚ) :=
  ⟨Nat.cast_ne_zero.mpr ha.ne', by
    rw [padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt ha hap), Nat.cast_zero]⟩

omit hp in
private lemma uneg {x : ℚ} (h : UnitAt p x) : UnitAt p (-x) :=
  ⟨neg_ne_zero.mpr h.1, by rw [padicValRat.neg,h.2]⟩

private lemma pert_half {x : ℚ} (hx : UnitAt p x) {r n : ℕ}
    (hn : 0<n) (hb : n < p^r) :
    UnitOne p (1 + x * (p:ℚ)^r / (n:ℚ)) := by
  have hu : padicValNat p n < r := by
    rw [← Nat.factorization_def n hp.out]
    by_contra! h
    exact hb.not_ge (Nat.le_of_dvd hn ((hp.out.pow_dvd_iff_le_factorization hn.ne').mpr h))
  have hpq : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hnq : (n:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  apply perturb (div_ne_zero (mul_ne_zero hx.1 (pow_ne_zero r hpq)) hnq)
  rw [padicValRat.div (mul_ne_zero hx.1 (pow_ne_zero r hpq)) hnq,
    padicValRat.mul hx.1 (pow_ne_zero r hpq),hx.2, zero_add,padicValRat.pow hpq,
    padicValRat.self hp.out.one_lt,mul_one,padicValRat.of_nat]
  omega

private lemma even_near {x : ℚ} (hx : UnitAt p x) (h5 : 5<p) {r t : ℕ}
    (ht : t < half p r) :
    UnitOne p (evenTerm (x*height (half p r)) t) := by
  have hh := canonical_length h5 r
  have h := pert_half hx (n:=2*(t+1)) (r:=r) (by omega) (by omega)
  rw [evenTerm,height_at r h5]
  convert h using 2
  push_cast
  field_simp

private lemma odd_near {x : ℚ} (hx : UnitAt p x) (h5 : 5<p) {r t : ℕ}
    (ht : t < half p r) :
    UnitOne p (oddTerm (x*height (half p r)) t) := by
  have hh := canonical_length h5 r
  have h := pert_half hx (n:=2*t+1) (r:=r) (by omega) (by omega)
  rw [oddTerm,height_at r h5]
  convert h using 2
  push_cast
  field_simp

private lemma range_unit {f : ℕ → ℚ} (n : ℕ) (h : ∀ t < n, UnitOne p (f t)) :
    UnitOne p (∏ t ∈ range n, f t) := by
  induction n with
  | zero => simpa using uone (p:=p)
  | succ n ih =>
    rw [prod_range_succ]
    exact (ih (fun t ht => h _ (by omega))).mul (h n (by omega))

private lemma neg_unit (j : Kind) {r k : ℕ} (h5 : 5<p) (hk : k < half p r) :
    UnitOne p (negativeFactors j (half p r) k) := by
  have one : UnitAt p (1:ℚ) := ⟨one_ne_zero, padicValRat.one⟩
  have three : UnitAt p (3:ℚ) := by exact_mod_cast unitAtSmall (p:=p) (a:=3) (by decide) (by omega)
  have five : UnitAt p (5:ℚ) := by exact_mod_cast unitAtSmall (p:=p) (a:=5) (by decide) (by omega)
  have a : UnitAt p (alpha j) := by cases j <;> first | exact three | exact five
  have b : UnitAt p (beta j) := by cases j <;> first | exact three | exact one
  have e : UnitAt p (e₁ j) := by cases j <;> first | exact one | exact uneg one
  have f : UnitAt p (e₂ j) := by cases j <;> first | exact one | exact uneg one
  unfold negativeFactors
  simp only [←neg_mul]
  apply UnitOne.mul
  · exact (range_unit _ (fun t ht => even_near (uneg e) h5 (by omega))).mul
      ((range_unit _ (fun t ht => even_near (uneg f) h5 (by omega))).pow 2)
  · apply range_unit
    intro t ht
    rw [negativeTerm,←neg_mul]
    exact ((even_near (uneg a) h5 (by omega)).mul ((odd_near b h5 (by omega)).pow 2)).inv

private lemma a_nonzero (s : ℕ) : a s ≠ 0 := by
  rw [a_eq,bin]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne') (pow_ne_zero _ (by norm_num))

private lemma a_near (h5 : 5<p) (k : ℕ) :
    UnitOne p (a (p*k) / a k) := by
  obtain ⟨e,he⟩ := Four.PrimeBlocks.normalized_unit h5 k
  have hh : UnitOne p (((4:ℚ)^(p-1))^k * a (p*k) / a k) := by
    refine ⟨(p:R p)^2*e,?_⟩
    convert he using 1
    ring
  have h4 := power_unit (p:=p) 1 (a:=4) (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  norm_num only [pow_one, Nat.cast_ofNat] at h4
  have h := (h4.pow k).inv.mul hh
  convert h using 1
  field_simp


private def nr (j : Kind) (m s : ℕ) := entry j m (m-s) / entry j m m

private theorem nr_nonzero (j : Kind) (m s : ℕ) : nr j m s ≠ 0 :=
  div_ne_zero (entry_ne _ _ _ (by omega)) (entry_ne _ _ _ (by omega))

private theorem neg_at (j : Kind) (m s : ℕ) (hs : 0 < s) (hle : s ≤ m) :
    nr j m s = (-(e₁ j*height m)/(s:ℚ)) * (-(e₂ j*height m)/(s:ℚ))^2 *
      (a s ^ 2)⁻¹ * negativeFactors j m (s-1) := by
  cases s with
  | zero => omega
  | succ t => simpa [nr, Nat.cast_succ] using negative_factor j m t hle

private theorem negative_ratio (j : Kind) (r k : ℕ) (h5 : 5 < p)
    (hk : 0 < k) (hle : k ≤ half p (r+1)) :
    UnitOne p (nr j (half p (r+2)) (p*k) / nr j (half p (r+1)) k) := by
  let m := half p (r+1)
  let m' := half p (r+2)
  have hsplit := split_half hp.out h5 (r+1)
  have hle' : p*k ≤ m' := by dsimp [m']; rw [hsplit]; exact (Nat.mul_le_mul_left _ hle).trans (by omega)
  have hpk : 0 < p*k := Nat.mul_pos hp.out.pos hk
  have q := ((a_near h5 k).pow 2).inv.mul ((neg_unit j (r:=r+2) (k:=p*k-1) h5 (by omega)).mul
      (neg_unit j (r:=r+1) (k:=k-1) h5 (by omega)).inv)
  convert q using 1
  have hw : negativeFactors j m (k-1) ≠ 0 := fun e => by
    have z := neg_at j m k hk hle
    rw [e,mul_zero] at z
    exact nr_nonzero _ _ _ z
  have hij : height m' = (p:ℚ)*height m := by
    rw [show m'=half p ((r+1)+1) from rfl,height_at _ h5, pow_succ,
      show m=half p (r+1) from rfl,height_at _ h5]
    ring
  change nr j m' _ / nr j m _ = _ * (negativeFactors j m' _ * (negativeFactors j m _)⁻¹)
  apply (div_eq_iff (nr_nonzero _ _ _)).mpr
  rw [neg_at j m' _ hpk hle', neg_at j m _ hk hle, hij, Nat.cast_mul]
  have hkq : (k:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hpq : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  field_simp [a_nonzero, hw]

/-- Alignment of every negative term at a multiple of p across consecutive levels. -/
theorem canonical_neg_align (j : Kind) (h5 : 5 < p) (r k : ℕ)
    (hk : 0 < k) (hle : k ≤ half p (r+1)) :
    ∃ e : R p, (canonicalRow p j).neg (r+2) (p*k) =
      (canonicalRow p j).neg (r+1) k * (1+(p:R p)*e) := by
  let m := half p (r+1)
  let m' := half p (r+2)
  have hpk := Nat.mul_pos hp.out.pos hk
  have hsplit := split_half hp.out h5 (r+1)
  have hle' : p*k ≤ m' := by dsimp [m']; rw [hsplit]; exact (Nat.mul_le_mul_left _ hle).trans (by omega)
  obtain ⟨e,he⟩ := negative_ratio j r k h5 hk hle
  refine ⟨e,?_⟩
  simp only [canonicalRow,if_neg hpk.ne',if_neg hk.ne']
  change rationalResidue p (nr j m' (p*k)) = rationalResidue p (nr j m k) * _
  have ho {s l : ℕ} (hs : 0 < s) (ht : s ≤ half p l) :
      0 ≤ padicValRat p (nr j (half p l) s) :=
    le_trans (by decide : (0:ℤ) ≤ 1)
      (entry_off_order j h5 (canonical_length h5 l) (by omega) (by omega : half p l - s ≠ half p l))
  apply Reduced.unique hp.out (reduce_nonneg (ho hpk hle'))
  have hh := reduced_mul (reduce_nonneg (ho hk hle)) he
  convert hh using 1
  field_simp [nr_nonzero]

end Four.Tower.PrimePower

