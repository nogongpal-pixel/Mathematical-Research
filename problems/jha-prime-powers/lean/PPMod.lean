/- Adapted for Lean 4.24 from google-deepmind/formal-papers, commit
7f25530861ff70bbdf0eaaf1e2710275dd63c378, Apache License 2.0.
Changes include import selection and compatibility with mathlib 4.24. -/
import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic


namespace Rat

/-! ### $M$-Integral Rationals and Modular Congruence on $\mathbb{Q}$ -/

/-- A rational number $x \in \mathbb{Q}$ is $M$-integral (`IsModIntegral M x`) if its reduced
denominator `x.den` is coprime to $M$. -/
@[expose]
def IsModIntegral (M : ℕ) (x : ℚ) : Prop :=
  x.den.Coprime M

/-- Decidability of `Rat.IsModIntegral M x`. -/
instance instDecidableIsModIntegral (M : ℕ) (x : ℚ) : Decidable (IsModIntegral M x) :=
  inferInstanceAs (Decidable (x.den.Coprime M))

/-- Definitional unfolding of `Rat.IsModIntegral`. -/
theorem isModIntegral_def (M : ℕ) (x : ℚ) :
    IsModIntegral M x = x.den.Coprime M :=
  rfl

/-- Characterization of `Rat.IsModIntegral`. -/
@[simp]
theorem isModIntegral_iff {M : ℕ} {x : ℚ} :
    IsModIntegral M x ↔ x.den.Coprime M :=
  Iff.rfl

/-- Two rational numbers $x, y \in \mathbb{Q}$ are congruent modulo $M$ (`Rat.QModEq M x y`) if
$x - y$ has reduced denominator coprime to $M$ and numerator divisible by $M$. -/
@[expose]
def QModEq (M : ℕ) (x y : ℚ) : Prop :=
  (x - y).den.Coprime M ∧ (M : ℤ) ∣ (x - y).num

/-- Decidability of `Rat.QModEq M x y`. -/
instance instDecidableModEq (M : ℕ) (x y : ℚ) : Decidable (QModEq M x y) :=
  inferInstanceAs (Decidable ((x - y).den.Coprime M ∧ (M : ℤ) ∣ (x - y).num))

/-- Definitional unfolding of `Rat.QModEq`. -/
theorem qModEq_def (M : ℕ) (x y : ℚ) :
    QModEq M x y = ((x - y).den.Coprime M ∧ (M : ℤ) ∣ (x - y).num) :=
  rfl

/-- Characterization of `Rat.QModEq`. -/
@[simp]
theorem qModEq_iff {M : ℕ} {x y : ℚ} :
    QModEq M x y ↔ (x - y).den.Coprime M ∧ (M : ℤ) ∣ (x - y).num :=
  Iff.rfl

/-- Key denominator-clearing lemma: if $q = a / b$ in $\mathbb{Q}$ with $b \in \mathbb{N}$,
$b \ne 0$, and $\gcd(b, M) = 1$, then `q.den` divides $b$, `IsModIntegral M q` holds, and
$(M : \mathbb{Z}) \mid a$ implies $(M : \mathbb{Z}) \mid q.\mathrm{num}$. -/
theorem isModIntegral_and_dvd_num_of_eq_div {M b : ℕ} {a : ℤ} {q : ℚ}
    (hb0 : b ≠ 0) (hbC : b.Coprime M) (hq : q = (a : ℚ) / (b : ℚ)) :
    IsModIntegral M q ∧ ((M : ℤ) ∣ a → (M : ℤ) ∣ q.num) := by
  have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
  have hdenQ : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
  have hCrossQ : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    have h1 : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := by rw [num_div_den, hq]
    exact (div_eq_div_iff hdenQ hbQ).mp h1
  have hCrossZ : q.num * (b : ℤ) = a * (q.den : ℤ) := by exact_mod_cast hCrossQ
  have hAbs : q.num.natAbs * b = a.natAbs * q.den := by
    have hZ := congrArg Int.natAbs hCrossZ
    simpa [Int.natAbs_mul] using hZ
  have hDenDvd : q.den ∣ b := by
    refine q.reduced.symm.dvd_of_dvd_mul_left ⟨a.natAbs, ?_⟩
    linarith [hAbs]
  have hInt : IsModIntegral M q := hbC.coprime_dvd_left hDenDvd
  refine ⟨hInt, fun hMa ↦ ?_⟩
  have hMaNat : M ∣ a.natAbs := Int.natCast_dvd.mp hMa
  have hDvdNat : M ∣ q.num.natAbs * b := hAbs ▸ dvd_mul_of_dvd_left hMaNat q.den
  exact Int.natCast_dvd.mpr (hbC.symm.dvd_of_dvd_mul_right hDvdNat)

/-- Integer casts are $M$-integral for every modulus $M$. -/
theorem isModIntegral_intCast (M : ℕ) (a : ℤ) : IsModIntegral M (a : ℚ) := by
  simp [IsModIntegral]

/-- Natural-number casts are $M$-integral for every modulus $M$. -/
theorem isModIntegral_natCast (M n : ℕ) : IsModIntegral M (n : ℚ) := by
  exact_mod_cast isModIntegral_intCast M n

/-- Zero is $M$-integral for every modulus $M$. -/
theorem isModIntegral_zero (M : ℕ) : IsModIntegral M 0 := by
  simp [IsModIntegral]

/-- One is $M$-integral for every modulus $M$. -/
theorem isModIntegral_one (M : ℕ) : IsModIntegral M 1 := by
  simp [IsModIntegral]

/-- Non-vacuity witness: on the nontrivial carrier $\mathbb{Q}$, there exist $3$-integral rationals
with denominator $> 1$, and there exist rationals that are not $3$-integral. -/
theorem exists_isModIntegral_and_not_isModIntegral :
    (∃ x : ℚ, IsModIntegral 3 x) ∧ (∃ y : ℚ, ¬ IsModIntegral 3 y) :=
  ⟨⟨1 / 2, by norm_num [IsModIntegral]⟩, ⟨1 / 3, by norm_num [IsModIntegral]⟩⟩

/-- Negation preserves $M$-integrality. -/
theorem IsModIntegral.neg {M : ℕ} {x : ℚ} (hx : IsModIntegral M x) : IsModIntegral M (-x) := by
  refine (isModIntegral_and_dvd_num_of_eq_div x.den_ne_zero hx (a := -x.num) ?_).1
  conv_lhs => rw [← num_div_den x]
  push_cast
  ring

/-- Addition preserves $M$-integrality. -/
theorem IsModIntegral.add {M : ℕ} {x y : ℚ} (hx : IsModIntegral M x) (hy : IsModIntegral M y) :
    IsModIntegral M (x + y) := by
  refine (isModIntegral_and_dvd_num_of_eq_div (mul_ne_zero x.den_ne_zero y.den_ne_zero)
    (hx.mul_left hy) (a := x.num * y.den + y.num * x.den) ?_).1
  have hx0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_ne_zero
  have hy0 : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_ne_zero
  conv_lhs => rw [← num_div_den x, ← num_div_den y]
  push_cast
  field_simp [hx0, hy0]

/-- Subtraction preserves $M$-integrality. -/
theorem IsModIntegral.sub {M : ℕ} {x y : ℚ} (hx : IsModIntegral M x) (hy : IsModIntegral M y) :
    IsModIntegral M (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

/-- Multiplication preserves $M$-integrality. -/
theorem IsModIntegral.mul {M : ℕ} {x y : ℚ} (hx : IsModIntegral M x) (hy : IsModIntegral M y) :
    IsModIntegral M (x * y) := by
  refine (isModIntegral_and_dvd_num_of_eq_div (mul_ne_zero x.den_ne_zero y.den_ne_zero)
    (hx.mul_left hy) (a := x.num * y.num) ?_).1
  conv_lhs => rw [← num_div_den x, ← num_div_den y]
  push_cast
  ring

/-- Natural powers preserve $M$-integrality. -/
theorem IsModIntegral.pow {M : ℕ} {x : ℚ} (hx : IsModIntegral M x) (n : ℕ) :
    IsModIntegral M (x ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact ih.mul hx

/-- Inverse of a rational whose numerator is coprime to $M$ (and nonzero) is $M$-integral. -/
theorem isModIntegral_inv_of_coprime {M : ℕ} {x : ℚ} (hx0 : x ≠ 0)
    (hNum : x.num.natAbs.Coprime M) : IsModIntegral M x⁻¹ := by
  have hNum0 : x.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (num_ne_zero.mpr hx0)
  have hInvEq : x⁻¹ = ((Int.sign x.num * (x.den : ℤ) : ℤ) : ℚ) / (x.num.natAbs : ℚ) := by
    have hxQ : (x.num : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (num_ne_zero.mpr hx0)
    have hSignMul : Int.sign x.num * (x.num.natAbs : ℤ) = x.num := Int.sign_mul_natAbs x.num
    have hSignSq : Int.sign x.num * Int.sign x.num = 1 := by
      rcases Int.sign_trichotomy x.num with h | h | h
      · rw [h]; rfl
      · exact (num_ne_zero.mpr hx0 (Int.sign_eq_zero_iff_zero.mp h)).elim
      · rw [h]; rfl
    conv_lhs => rw [← num_div_den x, inv_div]
    rw [div_eq_div_iff hxQ (Nat.cast_ne_zero.mpr hNum0)]
    have hZ : ((x.den : ℤ) * (x.num.natAbs : ℤ) : ℤ) = Int.sign x.num * (x.den : ℤ) * x.num := by
      calc (x.den : ℤ) * (x.num.natAbs : ℤ)
          = (Int.sign x.num * Int.sign x.num) * (x.den : ℤ) * (x.num.natAbs : ℤ) := by
              rw [hSignSq, one_mul]
        _ = Int.sign x.num * (x.den : ℤ) * (Int.sign x.num * (x.num.natAbs : ℤ)) := by ring
        _ = Int.sign x.num * (x.den : ℤ) * x.num := by rw [hSignMul]
    have hZQ := congrArg (Int.cast : ℤ → ℚ) hZ
    simpa [Int.cast_mul] using hZQ
  exact (isModIntegral_and_dvd_num_of_eq_div hNum0 hNum hInvEq).1

/-- Division by a natural number coprime to $M$ preserves $M$-integrality. -/
theorem IsModIntegral.div_natCast {M b : ℕ} {x : ℚ} (hx : IsModIntegral M x)
    (hb0 : b ≠ 0) (hbC : b.Coprime M) : IsModIntegral M (x / (b : ℚ)) :=
  hx.mul (isModIntegral_inv_of_coprime (Nat.cast_ne_zero.mpr hb0) (by simpa using hbC))

/-- Finite sums of $M$-integral rationals are $M$-integral. -/
theorem isModIntegral_sum {ι : Type*} {M : ℕ} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsModIntegral M (f i)) : IsModIntegral M (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Finite products of $M$-integral rationals are $M$-integral. -/
theorem isModIntegral_prod {ι : Type*} {M : ℕ} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsModIntegral M (f i)) : IsModIntegral M (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Equivalence, Algebraic Operations, and `ZMod` / Valuation Bridges for `Rat.QModEq` -/

/-- `Rat.QModEq M` is reflexive on $\mathbb{Q}$. -/
@[refl]
theorem QModEq.refl (M : ℕ) (x : ℚ) : QModEq M x x := by
  simp [QModEq]

/-- Non-vacuity witness: on $\mathbb{Q}$, there exist distinct rationals congruent modulo $9$ and
pairs not congruent modulo $9$. -/
theorem exists_modEq_and_not_modEq :
    (∃ x y : ℚ, x ≠ y ∧ QModEq 9 x y) ∧ (∃ x y : ℚ, ¬ QModEq 9 x y) :=
  ⟨⟨1 / 2, 19 / 2, by norm_num, by norm_num [QModEq]⟩, ⟨1 / 2, 3 / 2, by norm_num [QModEq]⟩⟩

/-- `Rat.QModEq M` is symmetric. -/
@[symm]
theorem QModEq.symm {M : ℕ} {x y : ℚ} (h : QModEq M x y) : QModEq M y x := by
  obtain ⟨hDen, k, hk⟩ := h
  have hEq : y - x = ((-(x - y).num : ℤ) : ℚ) / ((x - y).den : ℚ) := by
    conv_lhs => rw [← neg_sub, ← num_div_den (x - y)]
    push_cast; ring
  have hPair := isModIntegral_and_dvd_num_of_eq_div (x - y).den_ne_zero hDen hEq
  exact ⟨hPair.1, hPair.2 ⟨-k, by rw [hk]; ring⟩⟩

/-- Addition of modular congruences on $\mathbb{Q}$. -/
theorem QModEq.add {M : ℕ} {x₁ y₁ x₂ y₂ : ℚ} (h₁ : QModEq M x₁ y₁) (h₂ : QModEq M x₂ y₂) :
    QModEq M (x₁ + x₂) (y₁ + y₂) := by
  set d₁ := x₁ - y₁
  set d₂ := x₂ - y₂
  have hEq : (x₁ + x₂) - (y₁ + y₂) =
      ((d₁.num * d₂.den + d₂.num * d₁.den : ℤ) : ℚ) / ((d₁.den * d₂.den : ℕ) : ℚ) := by
    have hSub : (x₁ + x₂) - (y₁ + y₂) = d₁ + d₂ := by dsimp only [d₁, d₂]; ring
    conv_lhs => rw [hSub, ← num_div_den d₁, ← num_div_den d₂]
    have hd₁ : (d₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr d₁.den_ne_zero
    have hd₂ : (d₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr d₂.den_ne_zero
    push_cast; field_simp [hd₁, hd₂]
  have hPair := isModIntegral_and_dvd_num_of_eq_div
    (mul_ne_zero d₁.den_ne_zero d₂.den_ne_zero) (h₁.1.mul_left h₂.1) hEq
  exact ⟨hPair.1, hPair.2 (dvd_add (dvd_mul_of_dvd_left h₁.2 _) (dvd_mul_of_dvd_left h₂.2 _))⟩

/-- `Rat.QModEq M` is transitive. -/
@[trans]
theorem QModEq.trans {M : ℕ} {x y z : ℚ} (h₁ : QModEq M x y) (h₂ : QModEq M y z) :
    QModEq M x z := by
  have hSum := h₁.add h₂
  rw [qModEq_iff, show x - z = (x + y) - (y + z) by ring]
  exact hSum

/-- Negation of a modular congruence on $\mathbb{Q}$. -/
theorem QModEq.neg {M : ℕ} {x y : ℚ} (h : QModEq M x y) : QModEq M (-x) (-y) := by
  rw [qModEq_iff, show -x - -y = y - x by ring]
  exact h.symm

/-- Subtraction of modular congruences on $\mathbb{Q}$. -/
theorem QModEq.sub {M : ℕ} {x₁ y₁ x₂ y₂ : ℚ} (h₁ : QModEq M x₁ y₁) (h₂ : QModEq M x₂ y₂) :
    QModEq M (x₁ - x₂) (y₁ - y₂) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

/-- Weakening the modulus along divisibility $d \mid M$. -/
theorem QModEq.of_dvd {d M : ℕ} (hd : d ∣ M) {x y : ℚ} (h : QModEq M x y) : QModEq d x y :=
  ⟨h.1.coprime_dvd_right hd, Int.natCast_dvd_natCast.mpr hd |>.trans h.2⟩

/-- Multiplying a modular congruence on the left by an $M$-integral rational. -/
theorem QModEq.mul_left {M : ℕ} {c x y : ℚ} (hc : IsModIntegral M c) (h : QModEq M x y) :
    QModEq M (c * x) (c * y) := by
  set d := x - y
  have hEq : c * x - c * y = ((c.num * d.num : ℤ) : ℚ) / ((c.den * d.den : ℕ) : ℚ) := by
    have hSub : c * x - c * y = c * d := by dsimp only [d]; ring
    conv_lhs => rw [hSub, ← num_div_den c, ← num_div_den d]
    push_cast; ring
  have hPair := isModIntegral_and_dvd_num_of_eq_div
    (mul_ne_zero c.den_ne_zero d.den_ne_zero) (hc.mul_left h.1) hEq
  exact ⟨hPair.1, hPair.2 (dvd_mul_of_dvd_right h.2 _)⟩

/-- Multiplying a modular congruence on the right by an $M$-integral rational. -/
theorem QModEq.mul_right {M : ℕ} {c x y : ℚ} (hc : IsModIntegral M c) (h : QModEq M x y) :
    QModEq M (x * c) (y * c) := by
  rw [mul_comm x c, mul_comm y c]
  exact h.mul_left hc

/-- If $x \equiv y \pmod{M}$ and $y$ is $M$-integral, then $x$ is $M$-integral. -/
theorem QModEq.isModIntegral_left {M : ℕ} {x y : ℚ} (h : QModEq M x y) (hy : IsModIntegral M y) :
    IsModIntegral M x := by
  simpa using IsModIntegral.add h.1 hy

/-- If $x \equiv y \pmod{M}$ and $x$ is $M$-integral, then $y$ is $M$-integral. -/
theorem QModEq.isModIntegral_right {M : ℕ} {x y : ℚ} (h : QModEq M x y) (hx : IsModIntegral M x) :
    IsModIntegral M y :=
  h.symm.isModIntegral_left hx

/-- Product of modular congruences between $M$-integral rationals. -/
theorem QModEq.mul {M : ℕ} {x₁ y₁ x₂ y₂ : ℚ} (hx₁ : IsModIntegral M x₁)
    (hy₂ : IsModIntegral M y₂) (h₁ : QModEq M x₁ y₁) (h₂ : QModEq M x₂ y₂) :
    QModEq M (x₁ * x₂) (y₁ * y₂) :=
  (h₂.mul_left hx₁).trans (h₁.mul_right hy₂)

/-- Natural powers preserve modular congruence on $M$-integral rationals. -/
theorem QModEq.pow {M : ℕ} {x y : ℚ} (hx : IsModIntegral M x) (h : QModEq M x y) (n : ℕ) :
    QModEq M (x ^ n) (y ^ n) := by
  have hy : IsModIntegral M y := h.isModIntegral_right hx
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul (hx.pow n) hy h

/-- Finite sums preserve `Rat.QModEq M`. -/
theorem QModEq.sum {ι : Type*} {M : ℕ} (s : Finset ι) {f g : ι → ℚ}
    (h : ∀ i ∈ s, QModEq M (f i) (g i)) :
    QModEq M (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact QModEq.refl M 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Finite products of $M$-integral rationals preserve `Rat.QModEq M`. -/
theorem QModEq.prod {ι : Type*} {M : ℕ} (s : Finset ι) {f g : ι → ℚ}
    (hf : ∀ i ∈ s, IsModIntegral M (f i)) (h : ∀ i ∈ s, QModEq M (f i) (g i)) :
    QModEq M (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact QModEq.refl M 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hMem := Finset.mem_insert_self a s
    have hSub : ∀ i ∈ s, i ∈ insert a s := fun i hi ↦ Finset.mem_insert_of_mem hi
    have hgInt : IsModIntegral M (∏ i ∈ s, g i) :=
      isModIntegral_prod s g fun i hi ↦ (h i (hSub i hi)).isModIntegral_right (hf i (hSub i hi))
    exact (h a hMem).mul (hf a hMem) hgInt
      (ih (fun i hi ↦ hf i (hSub i hi)) (fun i hi ↦ h i (hSub i hi)))

/-- On integer casts, `Rat.QModEq M` coincides with `Int.QModEq M`. -/
@[grind =]
theorem qModEq_intCast_iff {M : ℕ} {a b : ℤ} :
    QModEq M (a : ℚ) (b : ℚ) ↔ a ≡ b [ZMOD M] := by
  rw [qModEq_iff, ← Int.cast_sub, den_intCast, num_intCast, Int.modEq_iff_dvd]
  simp only [Nat.coprime_one_left_eq_true, true_and]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨-k, by linarith⟩, fun ⟨k, hk⟩ ↦ ⟨-k, by linarith⟩⟩

/-- Multiplying both sides of `Rat.QModEq M x y` by `(p : ℚ)` lifts the modulus to `p * M`. -/
theorem QModEq.mul_natCast_modulus {p M : ℕ} {x y : ℚ} (h : QModEq M x y)
    (hpDen : (x - y).den.Coprime p) :
    QModEq (p * M) ((p : ℚ) * x) ((p : ℚ) * y) := by
  set d := x - y
  have hEq : (p : ℚ) * x - (p : ℚ) * y = (((p : ℤ) * d.num : ℤ) : ℚ) / (d.den : ℚ) := by
    have hSub : (p : ℚ) * x - (p : ℚ) * y = (p : ℚ) * d := by dsimp only [d]; ring
    conv_lhs => rw [hSub, ← num_div_den d]
    push_cast; ring
  have hPair := isModIntegral_and_dvd_num_of_eq_div d.den_ne_zero (hpDen.mul_right h.1) hEq
  refine ⟨hPair.1, hPair.2 ?_⟩
  rw [Nat.cast_mul]
  exact mul_dvd_mul_left (p : ℤ) h.2

/-- Totalized projection of a rational $x \in \mathbb{Q}$ to `ZMod M`, sending $a / b$ to
$(a \bmod M) \cdot (b \bmod M)^{-1}$. -/
@[expose]
def zmodOf (M : ℕ) (x : ℚ) : ZMod M :=
  (x.num : ZMod M) * (x.den : ZMod M)⁻¹

/-- Definitional unfolding of `Rat.zmodOf`. -/
theorem zmodOf_def (M : ℕ) (x : ℚ) :
    zmodOf M x = (x.num : ZMod M) * (x.den : ZMod M)⁻¹ :=
  rfl

/-- Two $M$-integral rationals are congruent modulo $M$ iff their `zmodOf M` residues agree. -/
theorem qModEq_iff_zmodOf_eq {M : ℕ} {x y : ℚ} (hx : IsModIntegral M x) (hy : IsModIntegral M y) :
    QModEq M x y ↔ zmodOf M x = zmodOf M y := by
  have ux : IsUnit (x.den : ZMod M) := by
    rw [← ZMod.coe_unitOfCoprime x.den hx]; exact Units.isUnit _
  have uy : IsUnit (y.den : ZMod M) := by
    rw [← ZMod.coe_unitOfCoprime y.den hy]; exact Units.isUnit _
  set d := x - y
  have hd : d.den.Coprime M := hx.sub hy
  have ud : IsUnit (d.den : ZMod M) := by
    rw [← ZMod.coe_unitOfCoprime d.den hd]; exact Units.isUnit _
  have hCrossQ : (d.num : ℚ) * (x.den : ℚ) * (y.den : ℚ) =
      ((x.num : ℚ) * (y.den : ℚ) - (y.num : ℚ) * (x.den : ℚ)) * (d.den : ℚ) := by
    have hdQ : (d.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr d.den_ne_zero
    have hxQ : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_ne_zero
    have hyQ : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_ne_zero
    have hSub : (d.num : ℚ) / (d.den : ℚ) =
        (x.num : ℚ) / (x.den : ℚ) - (y.num : ℚ) / (y.den : ℚ) := by
      simp only [num_div_den, d]
    rw [div_sub_div _ _ hxQ hyQ, div_eq_div_iff hdQ (mul_ne_zero hxQ hyQ)] at hSub
    linarith
  have hCrossZ : d.num * (x.den : ℤ) * (y.den : ℤ) =
      (x.num * (y.den : ℤ) - y.num * (x.den : ℤ)) * (d.den : ℤ) := by exact_mod_cast hCrossQ
  have hCastEq : (d.num : ZMod M) * (x.den : ZMod M) * (y.den : ZMod M) =
      ((x.num : ZMod M) * (y.den : ZMod M) - (y.num : ZMod M) * (x.den : ZMod M)) *
        (d.den : ZMod M) := by
    simpa [Int.cast_mul, Int.cast_sub, Int.cast_natCast] using
      congrArg (Int.cast : ℤ → ZMod M) hCrossZ
  rw [qModEq_iff, show x - y = d from rfl, and_iff_right hd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine ⟨fun h0 ↦ ?_, fun hEq ↦ ?_⟩
  · rw [h0, zero_mul, zero_mul] at hCastEq
    have hDiff0 : (x.num : ZMod M) * (y.den : ZMod M) -
        (y.num : ZMod M) * (x.den : ZMod M) = 0 := by
      have hMul := congrArg (· * (d.den : ZMod M)⁻¹) hCastEq.symm
      simpa [mul_assoc, ZMod.mul_inv_of_unit _ ud] using hMul
    have hStep := congrArg (fun z ↦ z * (x.den : ZMod M)⁻¹ * (y.den : ZMod M)⁻¹)
      (sub_eq_zero.mp hDiff0)
    dsimp only [zmodOf] at hStep ⊢
    have hL : (x.num : ZMod M) * (y.den : ZMod M) * (x.den : ZMod M)⁻¹ * (y.den : ZMod M)⁻¹ =
        (x.num : ZMod M) * (x.den : ZMod M)⁻¹ := by
      calc (x.num : ZMod M) * (y.den : ZMod M) * (x.den : ZMod M)⁻¹ * (y.den : ZMod M)⁻¹
          = (x.num : ZMod M) * (x.den : ZMod M)⁻¹ *
              ((y.den : ZMod M) * (y.den : ZMod M)⁻¹) := by ring
        _ = (x.num : ZMod M) * (x.den : ZMod M)⁻¹ := by rw [ZMod.mul_inv_of_unit _ uy, mul_one]
    have hR : (y.num : ZMod M) * (x.den : ZMod M) * (x.den : ZMod M)⁻¹ * (y.den : ZMod M)⁻¹ =
        (y.num : ZMod M) * (y.den : ZMod M)⁻¹ := by
      calc (y.num : ZMod M) * (x.den : ZMod M) * (x.den : ZMod M)⁻¹ * (y.den : ZMod M)⁻¹
          = (y.num : ZMod M) * (y.den : ZMod M)⁻¹ *
              ((x.den : ZMod M) * (x.den : ZMod M)⁻¹) := by ring
        _ = (y.num : ZMod M) * (y.den : ZMod M)⁻¹ := by rw [ZMod.mul_inv_of_unit _ ux, mul_one]
    rw [hL, hR] at hStep
    exact hStep
  · dsimp only [zmodOf] at hEq
    have hMul := congrArg (fun z ↦ z * (x.den : ZMod M) * (y.den : ZMod M)) hEq
    have hL : (x.num : ZMod M) * (x.den : ZMod M)⁻¹ * (x.den : ZMod M) * (y.den : ZMod M) =
        (x.num : ZMod M) * (y.den : ZMod M) := by
      rw [mul_assoc (x.num : ZMod M), ZMod.inv_mul_of_unit _ ux, mul_one]
    have hR : (y.num : ZMod M) * (y.den : ZMod M)⁻¹ * (x.den : ZMod M) * (y.den : ZMod M) =
        (y.num : ZMod M) * (x.den : ZMod M) := by
      calc (y.num : ZMod M) * (y.den : ZMod M)⁻¹ * (x.den : ZMod M) * (y.den : ZMod M)
          = (y.num : ZMod M) * (x.den : ZMod M) *
              ((y.den : ZMod M)⁻¹ * (y.den : ZMod M)) := by ring
        _ = (y.num : ZMod M) * (x.den : ZMod M) := by rw [ZMod.inv_mul_of_unit _ uy, mul_one]
    dsimp only at hMul
    rw [hL, hR] at hMul
    rw [sub_eq_zero.mpr hMul, zero_mul] at hCastEq
    have hStep := congrArg (fun z ↦ z * (y.den : ZMod M)⁻¹ * (x.den : ZMod M)⁻¹) hCastEq
    simpa [mul_assoc, ZMod.mul_inv_of_unit _ uy, ZMod.mul_inv_of_unit _ ux] using hStep


end Rat

