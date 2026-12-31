module

public import MirrorPeriods.Absolute.Formulas

/-!
# Convolution and exponentiation on the integer exponents
-/

@[expose] public section
noncomputable section
open MvPowerSeries Finset
open scoped Classical
namespace MirrorPeriods.Rows


open MirrorPeriods.Lattice Variables AS

variable {α β ι : Type} [Fintype α] [DecidableEq α] [DecidableEq β]

variable {c : Chart} {ρ : α → β} {j : α} {A B : QRing α}
variable {e : α → ℤ}

/-- In the true chart this includes decompositions with a negative distinguished index. -/
def decompositions (c : Chart) (ρ : α → β) (j : α) (e : α → ℤ) :
    Finset ((α → ℤ) × (α → ℤ)) :=
  if inCone c ρ j e then
    (antidiagonal (encode c ρ j e)).image (Prod.map (decode c ρ j) (decode c ρ j))
  else ∅

theorem cone_add {x y : α → ℤ} (hx : inCone c ρ j x) (hy : inCone c ρ j y) :
    inCone c ρ j (x+y) := by
  have h := decode_mem c ρ j (encode c ρ j x + encode c ρ j y)
  rwa [map_add,decode_encode _ _ _ hx,decode_encode _ _ _ hy] at h

theorem decompose_iff {t : (α → ℤ) × (α → ℤ)} :
    t ∈ decompositions c ρ j e ↔ inCone c ρ j t.1 ∧ inCone c ρ j t.2 ∧ t.1 + t.2 = e := by
  constructor
  · intro ht
    rw [decompositions] at ht
    split at ht
    · rename_i he
      obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp ht
      refine ⟨decode_mem _ _ _ _,decode_mem _ _ _ _,?_⟩
      change decode c ρ j x + decode c ρ j y = e
      rw [← map_add,show x+y = encode c ρ j e from mem_antidiagonal.mp hxy,decode_encode _ _ _ he]
    exact False.elim (notMem_empty _ ht)
  rintro ⟨hx,hy,rfl⟩
  have he := cone_add hx hy
  rw [decompositions,ite_eq_left he]
  refine mem_image.mpr ⟨(encode c ρ j t.1,encode c ρ j t.2),mem_antidiagonal.mpr ?_,?_⟩
  · apply decode_inj c ρ j
    rw [map_add,decode_encode _ _ _ hx,decode_encode _ _ _ hy,decode_encode _ _ _ he]
  exact Prod.ext (decode_encode _ _ _ hx) (decode_encode _ _ _ hy)

def convolution (c : Chart) (ρ : α → β) (j : α) (F G : (α → ℤ) → ℚ) (e : α → ℤ) : ℚ :=
  ∑ t ∈ decompositions c ρ j e, F t.1 * G t.2

theorem restore_mul (c : Chart) (ρ : α → β) (j : α) (A B : QRing α) :
    restore c ρ j (A*B) = convolution c ρ j (restore c ρ j A) (restore c ρ j B) := by
  funext x
  by_cases h : inCone c ρ j x
  · have hi := decode_inj c ρ j
    rw [restore,convolution,decompositions,ite_eq_left h,ite_eq_left h,coeff_mul,
      sum_image (hi.prodMap hi).injOn]
    simp only [Prod.map_fst,Prod.map_snd,restore_at]
  simp [restore,convolution,decompositions,h]

def OnCone (c : Chart) (ρ : α → β) (j : α) (F : (α → ℤ) → ℚ) : Prop :=
  ∀ x, ¬ inCone c ρ j x → F x = 0

theorem restore_support (c : Chart) (ρ : α → β) (j : α) (A : QRing α) :
    OnCone c ρ j (restore c ρ j A) := fun _ h => ite_eq_right h

theorem restore_onto {F : (α → ℤ) → ℚ} (h : OnCone c ρ j F) :
    ∃ A : QRing α, restore c ρ j A = F := by
  let R : QRing α := fun k => F (decode c ρ j k)
  refine ⟨R,funext fun x => ?_⟩
  by_cases hx : inCone c ρ j x
  · rw [restore,ite_eq_left hx]
    exact congrArg F (decode_encode _ _ _ hx)
  rw [restore,ite_eq_right hx,h x hx]

def identityArray (x : α → ℤ) : ℚ := if x = 0 then 1 else 0

theorem restore_one (c : Chart) (ρ : α → β) (j : α) :
    restore c ρ j 1 = identityArray := by
  funext x
  by_cases hx : inCone c ρ j x
  · obtain ⟨k,rfl⟩ : ∃ k, decode c ρ j k = x := ⟨_,decode_encode _ _ _ hx⟩
    rw [restore_at,coeff_one]
    simp only [identityArray,(decode_inj c ρ j).eq_iff' (map_zero _)]
  have hn : x ≠ 0 := fun h => hx (by rw [h,← map_zero (decode c ρ j)]; exact decode_mem _ _ _ _)
  rw [restore,ite_eq_right hx,identityArray,ite_eq_right hn]

def convPow (c : Chart) (ρ : α → β) (j : α) (F : (α → ℤ) → ℚ) :
    ℕ → (α → ℤ) → ℚ
  | 0 => identityArray
  | n+1 => convolution c ρ j (convPow c ρ j F n) F

theorem restore_pow (c : Chart) (ρ : α → β) (j : α) (A : QRing α) (n : ℕ) :
    restore c ρ j (A^n) = convPow c ρ j (restore c ρ j A) n := by
  induction n with
  | zero => rw [pow_zero,restore_one,convPow]
  | succ n ih => rw [pow_succ,restore_mul,ih,convPow]

def taylor (c : Chart) (ρ : α → β) (j : α) (F : (α → ℤ) → ℚ) (e : α → ℤ) : ℚ :=
  ∑ n ∈ range ((encode c ρ j e).degree+1), convPow c ρ j F n e / (n.factorial : ℚ)

theorem taylor_finite (c : Chart) (ρ : α → β) (j : α) (hz : constantCoeff A = 0)
    {n : ℕ} (hn : (encode c ρ j e).degree < n) :
    convPow c ρ j (restore c ρ j A) n e = 0 := by
  rw [← restore_pow,restore]
  split
  · exact coeff_of_lt_order ((Nat.cast_lt.mpr hn).trans_le
      (le_order_pow_of_constantCoeff_eq_zero n hz))
  rfl

theorem restore_exp (c : Chart) (ρ : α → β) (j : α) (hz : constantCoeff A = 0) :
    restore c ρ j (expSeries A) = taylor c ρ j (restore c ρ j A) := by
  funext x
  by_cases h : inCone c ρ j x
  · simp only [taylor,← restore_pow,restore,ite_eq_left h,coeff_expSeries hz]
  simp [taylor,← restore_pow,restore,h]

variable [Fintype β]

def rawNumerator (c : Chart) (v : α → ι → ℤ) (ρ : α → β) (j : α) : (α → ℤ) → ℚ :=
  match c with
  | .naive => phi v ρ j
  | .trueMap => phi v ρ j + tau v ρ j

theorem original_numerator (c : Chart) (v : α → ι → ℤ) (ρ : α → β) (j : α) :
    restore c ρ j (numerator c v ρ j) = rawNumerator c v ρ j := by
  cases c
  exacts [phi_numerator _ _ _,tau_numerator _ _ _]

/-- Division is characterized on the integer exponent arrays, including the boundary
where the marked exponent is zero. -/
theorem log_unique (c : Chart) (v : α → ι → ℤ) (ρ : α → β) (j : α) (F : (α → ℤ) → ℚ) :
    OnCone c ρ j F ∧ convolution c ρ j F (phiZero v ρ) = rawNumerator c v ρ j ↔
      F = restore c ρ j (logMirror c v ρ j) := by
  have hp : constantCoeff (period c v ρ j) ≠ 0 := by rw [period_const]; exact one_ne_zero
  rw [← original_period c v ρ j,← original_numerator]
  constructor
  · rintro ⟨hf,he⟩
    obtain ⟨P,rfl⟩ := restore_onto hf
    rw [← restore_mul] at he
    have hm := restore_inj c ρ j he
    rw [logMirror,← hm,mul_assoc,MvPowerSeries.mul_inv_cancel _ hp,mul_one]
  rintro rfl
  refine ⟨restore_support _ _ _ _,?_⟩
  rw [← restore_mul, logMirror, mul_assoc, MvPowerSeries.inv_mul_cancel _ hp,mul_one]

/-- The factorial arrays, convolution and finite Taylor sums alone suffice to
state both integrality assertions. No auxiliary-series hypothesis is imposed. -/
theorem array_integrality {v : α → ι → ℤ} (hD : Contracting (delta v ρ))
    (c : Chart) (j : α) :
    ∃! L : (α → ℤ) → ℚ, (OnCone c ρ j L ∧
      convolution c ρ j L (phiZero v ρ) = rawNumerator c v ρ j) ∧
      (∀ e n, (encode c ρ j e).degree < n → convPow c ρ j L n e = 0) ∧
      (∀ e, ∃ z : ℤ, (z:ℚ) = taylor c ρ j L e) := by
  refine ⟨restore c ρ j (logMirror c v ρ j),⟨(log_unique _ _ _ _ _).mpr rfl,
    fun _ _ => taylor_finite c ρ j (log_const _ _ _ _),?_⟩,fun F h => (log_unique _ _ _ _ F).mp h.1⟩
  intro x
  rw [← restore_exp c ρ j (log_const _ _ _ _)]
  unfold restore
  split
  · exact integrality_contracting hD c j _
  exact ⟨0,Int.cast_zero⟩

theorem coordinate_taylor (c : Chart) (v : α → ι → ℤ) (ρ : α → β) (j : α)
    (F : (α → ℤ) → ℚ) (hf : OnCone c ρ j F)
    (he : convolution c ρ j F (phiZero v ρ) = rawNumerator c v ρ j) (x : α → ℤ) :
    coordinate c v ρ j x = taylor c ρ j F (x - Pi.single j 1) := by
  rw [(log_unique _ _ _ _ _).mp ⟨hf,he⟩,← restore_exp _ _ _ (log_const _ _ _ _)]
  rfl

end MirrorPeriods.Rows
