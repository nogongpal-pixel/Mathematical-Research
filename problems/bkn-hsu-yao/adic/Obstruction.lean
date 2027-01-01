/-
Model ID: GPT-6 (exact ID unavailable)
The minimal-Levi coefficient obstruction with actual complex scalars.
-/
import Haar
noncomputable section
namespace BKN.Five

/-- m,n are signed. k=d-m, l=2d-n are nonnegative on the support. -/
def coeff (a : ℂ) : Series ℂ := fun d k l =>
  let m := (d:ℤ) - (k:ℤ)
  let n := ((2*d:ℕ):ℤ) - (l:ℤ)
  a^d * ((5:ℂ)^(m+n) * (mass d m n : ℂ))

def finite (f : Series ℂ) : Prop :=
  {x : ℕ × ℕ × ℕ | f x.1 x.2.1 x.2.2 ≠ 0}.Finite

def data (a : ℂ) (ha : a ≠ 0) : Scalars ℂ where
  zero := 0
  one := 1
  nz := one_ne_zero
  sub := (· - ·)
  subZero := sub_zero
  subEq := fun _ _ => sub_eq_zero.mp
  q := (5 * ·)
  qOne := by norm_num
  qZero := mul_zero _
  qInj := mul_left_cancel₀ (by norm_num)
  a := (a * ·)
  aZero := mul_zero _
  aInj := mul_left_cancel₀ ha

lemma boundedOfFinite (a : ℂ) (ha : a ≠ 0) (f : Series ℂ) (h : finite f) :
    (data a ha).boundedDegree f :=
  let ⟨D,hD⟩ := (Set.Finite.image Prod.fst h).bddAbove
  ⟨D+1, fun d hd k l => Classical.byContradiction fun hn =>
    (Nat.not_le_of_gt hd) (hD (Set.mem_image_of_mem Prod.fst (x := (d,k,l)) hn))⟩

lemma iter_mul (b : ℂ) : ∀ n x, Scalars.iter (b * ·) n x = b^n * x
  | 0, x => by simp [Scalars.iter]
  | n+1, x =>
    (congrArg (b * ·) (iter_mul b n x)).trans
      ((mul_assoc _ _ _).symm.trans (congrArg (· * x) (pow_succ' b n).symm))

lemma coeff₁ (a : ℂ) (ha : a ≠ 0) (d : ℕ) :
    coeff a d 0 (2*d) = (data a ha).orbit (data a ha).first d :=
  let eq := (data a ha).firstIter (fun x => mul_left_comm (5:ℂ) a x) d
  Eq.trans (b := a^d * ((5:ℂ)^d * 1))
    (by simp only [coeff, Nat.cast_zero, sub_zero, sub_self, add_zero, zpow_natCast,
      show mass d (d:ℤ) 0 = 1 from boundaryMass d d 0 rfl,Complex.ofReal_one])
    (Eq.trans (by simp only [data,iter_mul]) eq.symm)

lemma coeff₂ (a : ℂ) (ha : a ≠ 0) (d : ℕ) :
    coeff a d d 0 = (data a ha).orbit (data a ha).second d :=
  let eq := (data a ha).secondIter (fun x => mul_left_comm (5:ℂ) a x) d
  Eq.trans (b := a^d * ((5:ℂ)^(2*d) * 1))
    (by simp only [coeff, Nat.cast_zero, sub_zero, sub_self, zero_add, zpow_natCast,
      show mass d 0 ((2*d:ℕ):ℤ) = 1 from boundaryMass d 0 (2*d) (Nat.zero_add _),Complex.ofReal_one])
    (Eq.trans (by simp only [data,iter_mul]) eq.symm)

theorem noFiniteSupport (a : ℂ) (ha : a ≠ 0) :
    ¬ (finite ((data a ha).euler (coeff a)) ∨ finite (coeff a)) :=
  fun h => (data a ha).obstruction (coeff a) ⟨coeff₁ a ha, coeff₂ a ha⟩
    (h.imp (boundedOfFinite a ha _) (boundedOfFinite a ha _))

end BKN.Five
#print axioms BKN.Five.noFiniteSupport
