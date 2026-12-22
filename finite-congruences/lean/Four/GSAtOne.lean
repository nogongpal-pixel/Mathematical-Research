import Four.GSDefs
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Specialization at one by pointwise arithmetic on integral polynomial representatives.
The denominator stays prime to n after evaluation, including for negative shifts. -/
namespace Four.GS
noncomputable section
open Finset Polynomial
variable {n : ℕ} {f g : F} {x y : ℚ}

private lemma poly (hp : n.Prime) (P : ℤ[X]) :
    PairAtOne n (intRat P) ((P.eval 1 : ℤ) : ℚ) :=
  ⟨P,1, by simpa using (Nat.prime_iff_prime_int.mp hp).not_dvd_one,
    by simp [intRat], by simp⟩

private lemma pairOne (hp : n.Prime) : PairAtOne n 1 1 := by
  simpa [intRat] using poly hp (1 : ℤ[X])

private lemma pairQ (hp : n.Prime) : PairAtOne n q 1 := by
  simpa [q, intRat] using poly hp (X : ℤ[X])

private lemma pairZero (hp : n.Prime) : PairAtOne n 0 0 := by
  simpa [intRat] using poly hp (0 : ℤ[X])

private lemma pairNegOne (hp : n.Prime) : PairAtOne n (-1) (-1) := by
  simpa [intRat] using poly hp (-1 : ℤ[X])


private lemma PairAtOne.mul (hf : PairAtOne n f x) (hp : n.Prime) (hg : PairAtOne n g y) :
    PairAtOne n (f*g) (x*y) :=
  match hf, hg with
  | ⟨A,B,hB,hf,hx⟩, ⟨C,D,hD,hg,hy⟩ =>
    ⟨A*C,B*D,
      by simpa only [eval_mul] using (Nat.prime_iff_prime_int.mp hp).not_dvd_mul hB hD,
      by simpa only [intRat, Polynomial.map_mul, map_mul, mul_mul_mul_comm f g] using
        congrArg₂ (· * ·) hf hg,
      by simpa only [eval_mul, Int.cast_mul, mul_mul_mul_comm x y] using
        congrArg₂ (· * ·) hx hy⟩


private lemma addRel {R : Type*} [CommRing R] {a b c d u v : R}
    (h : u*b=a) (i : v*d=c) : (u+v)*(b*d)=a*d+c*b := by
  simp only [← h, ← i, add_mul, mul_assoc, mul_comm d b]

private lemma PairAtOne.add (hf : PairAtOne n f x) (hp : n.Prime) (hg : PairAtOne n g y) :
    PairAtOne n (f+g) (x+y) :=
  match hf, hg with
  | ⟨A,B,hB,hf,hx⟩, ⟨C,D,hD,hg,hy⟩ =>
    ⟨A*D+C*B,B*D,
      by simpa only [eval_mul] using (Nat.prime_iff_prime_int.mp hp).not_dvd_mul hB hD,
      by simpa only [intRat, Polynomial.map_add, map_add, Polynomial.map_mul, map_mul] using addRel hf hg,
      by simpa only [eval_add, Int.cast_add, eval_mul, Int.cast_mul] using addRel hx hy⟩

private lemma PairAtOne.pow (hf : PairAtOne n f x) (hp : n.Prime) (k : ℕ) :
    PairAtOne n (f^k) (x^k) :=
  Nat.rec (motive := fun j => PairAtOne n (f^j) (x^j))
    (by simpa using pairOne hp)
    (fun j h => by simpa only [pow_succ] using h.mul hp hf) k


private lemma intRatNe {A : ℤ[X]} (ha : ¬(n:ℤ) ∣ A.eval 1) : intRat A ≠ 0 :=
  RatFunc.algebraMap_ne_zero (fun h => ha (by
    simpa only [(Polynomial.map_injective _ (Int.cast_injective (α:=ℚ))).eq_iff.mp
      (h.trans (Polynomial.map_zero _).symm), eval_zero] using (dvd_zero (n:ℤ))))

private lemma invRel {R : Type*} [Field R] {u a b : R} (h : u*b=a) (ha : a ≠ 0) :
    u⁻¹*a=b :=
  (congrArg (u⁻¹ * ·) h).symm.trans (inv_mul_cancel_left₀
    (left_ne_zero_of_mul (h ▸ ha : u*b ≠ 0)) _)

private lemma PairAtOne.inv {a : ℕ} (hf : PairAtOne n f (a:ℚ)) (hp : n.Prime) (ha : ¬ n ∣ a) :
    PairAtOne n f⁻¹ (a:ℚ)⁻¹ :=
  match hf with
  | ⟨A,B,hB,hf,hx⟩ =>
    have hx' : (a:ℤ)*B.eval 1 = A.eval 1 :=
      Int.cast_injective (α:=ℚ) (by simpa only [Int.cast_mul,Int.cast_natCast] using hx)
    have hA : ¬ (n:ℤ) ∣ A.eval 1 :=
      hx' ▸ (Nat.prime_iff_prime_int.mp hp).not_dvd_mul (mt Int.natCast_dvd_natCast.mp ha) hB
    ⟨B,A,hA,invRel hf (intRatNe hA),invRel hx (Int.cast_ne_zero.mpr
       (fun h => hA (h.symm ▸ dvd_zero _)))⟩


private lemma qNe : q ≠ 0 := RatFunc.algebraMap_ne_zero X_ne_zero
private lemma subqNe : 1 - q ≠ 0 :=
  sub_ne_zero.mpr (fun h => zero_ne_one (α := ℚ)
    (by simpa using congrArg (eval 0) ((RatFunc.algebraMap_injective ℚ)
      (show algebraMap ℚ[X] F X = algebraMap ℚ[X] F 1 from h.symm.trans (map_one _).symm))))

private lemma pairShift (hp : n.Prime) (i : ℤ) :
    PairAtOne n ((1-q^i)/(1-q)) (i:ℚ) := by
  induction i using Int.induction_on with
  | zero => simpa using pairZero hp
  | succ i ih =>
      convert (ih.mul hp (pairQ hp)).add hp (pairOne hp) using 1
      · rw [zpow_add₀ qNe, zpow_one, div_mul_eq_mul_div, div_add_one subqNe]
        ring
      · simp
  | pred i ih =>
      convert (ih.add hp (pairNegOne hp)).mul hp
        (PairAtOne.inv (a:=1) (by simpa using pairQ hp) hp hp.not_dvd_one) using 1
      · rw [zpow_sub₀ qNe, zpow_one, ← sub_eq_add_neg, div_sub_one subqNe, div_mul_eq_mul_div, div_eq_mul_inv _ q]
        simp only [sub_sub_sub_cancel_left, sub_mul, mul_inv_cancel₀ qNe]
      · simp [sub_eq_add_neg]

private lemma ratio (hp : n.Prime) (a : ℤ) (b : ℕ) (hb : ¬ n ∣ b) :
    PairAtOne n ((1-q^a)/(1-q^b)) ((a:ℚ)/b) := by
  rw [← div_div_div_cancel_right₀ subqNe (1-q^a) (1-q^b)]
  simpa only [← div_eq_mul_inv] using
    (pairShift hp a).mul hp (PairAtOne.inv (a:=b)
      (by simpa only [Int.cast_natCast,zpow_natCast] using pairShift hp (b:ℤ)) hp hb)


private lemma pairsSum (hp : n.Prime) {u : ℕ → F} {v : ℕ → ℚ} {b : ℕ}
    (h : ∀ i < b, PairAtOne n (u i) (v i)) :
    PairAtOne n (∑ i ∈ range b, u i) (∑ i ∈ range b, v i) := by
  induction b with
  | zero => simpa using pairZero hp
  | succ b ih =>
    simpa only [sum_range_succ] using
      (ih (fun j hj => h j (Nat.lt_succ_of_lt hj))).add hp (h b b.lt_succ_self)

private lemma pairsProd (hp : n.Prime) {u : ℕ → F} {v : ℕ → ℚ} {b : ℕ}
    (h : ∀ i < b, PairAtOne n (u i) (v i)) :
    PairAtOne n (∏ i ∈ range b, u i) (∏ i ∈ range b, v i) := by
  induction b with
  | zero => simpa using pairOne hp
  | succ b ih =>
    simpa only [prod_range_succ] using
      (ih (fun j hj => h j (Nat.lt_succ_of_lt hj))).mul hp (h b b.lt_succ_self)

/-- The q-sum and its ordinary specialization have integral polynomial
representatives with denominator prime to n at one. The count b can be
any number of summands up to and including n. -/
theorem atOne {d n D M m l b : ℕ} {r : ℤ} (a : Params d n D M m l r)
    (hp : n.Prime) (hb : b ≤ n) :
    PairAtOne n (qSum d D r b) (ordinarySum d r b) := by
  refine pairsSum hp (fun k hk => PairAtOne.mul ?_ hp (PairAtOne.pow (pairsProd hp (fun j hj => ?_)) hp _))
  · simpa using (pairShift hp (2*(d:ℤ)*k + r)).mul hp (((pairQ hp).pow hp d).pow hp (D*k))
  · simpa using ratio hp (r+(d:ℤ)*j) (d*(j+1))
      (fun hd => (Nat.not_le_of_gt (lt_of_le_of_lt hj (lt_of_lt_of_le hk hb)))
        (Nat.le_of_dvd (Nat.succ_pos j) (a.dn.symm.dvd_of_dvd_mul_left hd)))

end
end Four.GS
