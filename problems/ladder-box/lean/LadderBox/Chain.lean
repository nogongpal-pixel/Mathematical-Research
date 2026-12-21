import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Finite chain identities in Section 1 of the ladder-box note.
The sites are indexed from 0, so edge i joins site i to its predecessor,
with the left boundary grounded. The last site has no outgoing edge in D Q D.
-/

namespace LadderBox
open Matrix Finset
open scoped Matrix

variable {n : ℕ}

/-- Backward difference with zero boundary value to the left. -/
def chainDiff (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - Matrix.of (fun i j => if i.val = j.val + 1 then 1 else 0)

/-- Partial summation from the left. -/
def chainSum (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun i j => if j ≤ i then 1 else 0)

theorem chainDiff_mul_sum (n : ℕ) : chainDiff n * chainSum n = 1 := by
  ext i j
  rw [chainDiff, sub_mul, one_mul, sub_apply, Matrix.mul_apply, one_apply]
  by_cases hi : i.val = 0
  · have h : ∀ k : Fin n, i.val ≠ k.val + 1 := by intro k; omega
    simp only [chainSum, of_apply, h, if_false, zero_mul, sum_const_zero, sub_zero]
    simp only [show j ≤ i ↔ i = j by omega]
  · let p : Fin n := ⟨i.val - 1, by omega⟩
    have hp : i.val = p.val + 1 := by unfold p; simp; omega
    rw [Finset.sum_eq_single p]
    · simp only [chainSum, of_apply, hp, if_true, one_mul]
      split_ifs <;> first | omega | ring
    · intro k _ hne
      have : i.val ≠ k.val + 1 := by omega
      simp [this]
    · simp

theorem chainDiff_det (n : ℕ) : (chainDiff n).det = 1 := by
  rw [Matrix.det_of_lowerTriangular]
  · simp [chainDiff]
  · intro i j h
    change i < j at h
    have : i.val ≠ j.val + 1 := by omega
    simp [chainDiff, ne_of_lt h, this]

/-- Grounded chain Laplacian. -/
noncomputable def chainLaplacian (h : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (chainDiff n)ᵀ * diagonal (fun i => (h i)⁻¹) * chainDiff n

private theorem diagonal_cancel {d : Fin n → ℝ} (hd : ∀ i, d i ≠ 0) :
    diagonal (fun i => (d i)⁻¹) * diagonal d = 1 := by
  rw [diagonal_mul_diagonal]
  simp [hd]

variable {r h : Fin n → ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}

theorem chain_det (hr : ∀ i, r i ≠ 0)
    (heq : diagonal r * Q * diagonal r = chainLaplacian h) :
    Q.det = ∏ i, (r i)⁻¹ ^ 2 / h i := by
  have hd := congrArg Matrix.det heq
  simp only [chainLaplacian, det_mul, det_diagonal, det_transpose, chainDiff_det,
    one_mul, mul_one, prod_inv_distrib] at hd
  rw [prod_div_distrib, prod_pow, prod_inv_distrib]
  have hn : ∏ i, r i ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => hr i)
  rw [div_eq_mul_inv, ← hd]
  field_simp

theorem chain_inverse (hr : ∀ i, r i ≠ 0) (hh : ∀ i, h i ≠ 0)
    (heq : diagonal r * Q * diagonal r = chainLaplacian h) :
    Q⁻¹ = diagonal r * (chainSum n * diagonal h * (chainSum n)ᵀ) * diagonal r := by
  have htr : (chainDiff n)ᵀ * (chainSum n)ᵀ = 1 := by
    rw [← transpose_mul, Matrix.mul_eq_one_comm.mp (chainDiff_mul_sum n), transpose_one]
  have hm : chainLaplacian h * (chainSum n * diagonal h * (chainSum n)ᵀ) = 1 := by
    rw [chainLaplacian, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (chainDiff n),
      chainDiff_mul_sum, mul_one, Matrix.mul_assoc _ _ (diagonal h), diagonal_cancel hh, mul_one, htr]
  apply Matrix.inv_eq_right_inv
  rw [← heq] at hm
  have he := congrArg (fun M => diagonal (fun i => (r i)⁻¹) * M * diagonal r) hm
  simp only [← Matrix.mul_assoc, diagonal_cancel hr, one_mul, mul_one] at he ⊢
  exact he

theorem chain_green_entry (hr : ∀ i, r i ≠ 0) (hh : ∀ i, h i ≠ 0)
    (heq : diagonal r * Q * diagonal r = chainLaplacian h) (i j : Fin n) :
    Q⁻¹ i j = r i * r j * ∑ k : Fin n with k ≤ min i j, h k := by
  rw [chain_inverse hr hh heq, mul_diagonal, diagonal_mul, Matrix.mul_apply,
    mul_right_comm (r i), Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  simp only [mul_diagonal, transpose_apply, chainSum, of_apply, le_min_iff]
  split_ifs <;> first | omega | ring

/-- The weighted tails A or B in Section 1. -/
def chainTail (r a : Fin n → ℝ) (k : Fin n) : ℝ :=
  ∑ i : Fin n with k ≤ i, r i * a i

private theorem chainTail_mul (r a : Fin n → ℝ) :
    ((chainSum n)ᵀ *ᵥ diagonal r *ᵥ a) = chainTail r a := by
  funext k
  rw [mulVec, dotProduct, chainTail, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rw [mulVec_diagonal, transpose_apply]
  simp [chainSum, ite_mul]

theorem chain_bilinear (hr : ∀ i, r i ≠ 0) (hh : ∀ i, h i ≠ 0)
    (heq : diagonal r * Q * diagonal r = chainLaplacian h) (a b : Fin n → ℝ) :
    a ⬝ᵥ Q⁻¹ *ᵥ b = ∑ k, h k * chainTail r a k * chainTail r b k := by
  rw [chain_inverse hr hh heq]
  simp only [← mulVec_mulVec, chainTail_mul]
  rw [dotProduct_mulVec, dotProduct_mulVec, ← mulVec_transpose, ← mulVec_transpose,
    diagonal_transpose, chainTail_mul, dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  rw [mulVec_diagonal]
  ring

/-- Algebraic cancellation of the three absolute Jacobian factors from Section 1.
The separate change-of-variables differentiation is outside this identity. -/
theorem chain_jacobian_product {r h : Fin (n+1) → ℝ}
    {Q : Matrix (Fin (n+1)) (Fin (n+1)) ℝ}
    (hr : ∀ i, r i ≠ 0) (hh : ∀ i, h i ≠ 0)
    (heq : diagonal r * Q * diagonal r = chainLaplacian h) :
    let prev := Fin.cons (α := fun _ : Fin (n+1) => ℝ) 1 (fun i => r i.castSucc)
    Q.det / (∏ i, r i) *
      ((∏ i, (r i)⁻¹) * (r (Fin.last n))⁻¹ *
        ∏ i, (h i ^ 2 * prev i * r i)⁻¹) *
      (∏ i, r i ^ 2 * h i) = Q.det ^ 2 := by
  intro prev
  have hp : (∏ i, prev i) * r (Fin.last n) = ∏ i, r i := by
    rw [Fin.prod_univ_succ prev, Fin.prod_univ_castSucc r]
    simp [prev]
  have hn : (∏ i, r i) ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => hr i)
  have hm : (∏ i, h i) ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => hh i)
  have hv : (∏ i, prev i) ≠ 0 := left_ne_zero_of_mul (hp ▸ hn)
  have hl := hr (Fin.last n)
  rw [chain_det hr heq]
  simp only [prod_div_distrib, prod_inv_distrib, prod_pow, prod_mul_distrib]
  field_simp
  rw [mul_comm]; exact hp.symm

private theorem chainLaplacian_above (h : Fin n → ℝ) {i j : Fin n} (hij : i < j) :
    chainLaplacian h i j = if j.val = i.val + 1 then -(h j)⁻¹ else 0 := by
  rw [chainLaplacian, Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [mul_diagonal, transpose_apply]
    simp [chainDiff, (ne_of_lt hij).symm, ite_mul]
    split <;> simp
  · intro k _ hne
    rw [mul_diagonal, transpose_apply]
    by_cases hk : k.val = j.val + 1
    · have hki : k ≠ i := by omega
      have hk' : k.val ≠ i.val + 1 := by omega
      simp [chainDiff, hki, hk']
    · simp [chainDiff, hne, hk]
  · simp

private theorem chainLaplacian_row (h : Fin (n+1) → ℝ) :
    chainLaplacian h *ᵥ (fun _ => 1) = Pi.single 0 (h 0)⁻¹ := by
  have hc : chainSum (n+1) *ᵥ Pi.single 0 1 = (fun _ => 1) := by
    rw [mulVec_single_one]
    funext i
    simp [chainSum]
  rw [chainLaplacian, ← hc, ← mulVec_mulVec, mulVec_mulVec _ (chainDiff _),
    chainDiff_mul_sum, one_mulVec, ← mulVec_mulVec, diagonal_mulVec_single, mulVec_single]
  funext i
  by_cases hi : i = 0
  · subst i
    simp [chainDiff]
  · simp [chainDiff, hi]

/-- Factorization from the tridiagonal off-diagonal entries and Q r = c₀ e₀.
Here c i labels the edge on the left of i. The right terminal's conductance
enters only through the diagonal of Q and its effect on r. -/
theorem chain_factorization {Q : Matrix (Fin (n+1)) (Fin (n+1)) ℝ}
    {c r h : Fin (n+1) → ℝ} (hs : Qᵀ = Q)
    (hoff : ∀ i j : Fin (n+1), i < j → Q i j = if j.val = i.val + 1 then -c j else 0)
    (hQr : Q *ᵥ r = Pi.single 0 (c 0))
    (h0 : h 0 = (c 0 * r 0)⁻¹)
    (hedge : ∀ i j : Fin (n+1), j.val = i.val + 1 → h j = (c j * r i * r j)⁻¹) :
    diagonal r * Q * diagonal r = chainLaplacian h := by
  let M := diagonal r * Q * diagonal r
  have hm : Mᵀ = M := by
    simp only [M, transpose_mul, diagonal_transpose, hs, Matrix.mul_assoc]
  have hl : (chainLaplacian h)ᵀ = chainLaplacian h := by
    simp only [chainLaplacian, transpose_mul, diagonal_transpose, transpose_transpose,
      Matrix.mul_assoc]
  have hu : ∀ i j, i < j → M i j = chainLaplacian h i j := by
    intro i j hij
    unfold M
    rw [chainLaplacian_above h hij, mul_diagonal, diagonal_mul, hoff i j hij]
    split_ifs with he
    · rw [hedge i j he, inv_inv]
      ring
    · ring
  have ho : ∀ i j, i ≠ j → M i j = chainLaplacian h i j := by
    intro i j hne
    rcases lt_or_gt_of_ne hne with hij | hij
    · exact hu i j hij
    · rw [← hm, ← hl, transpose_apply, transpose_apply]
      exact hu j i hij
  have hv : diagonal r *ᵥ (fun _ => 1) = r := by
    funext i
    rw [mulVec_diagonal, mul_one]
  have hsum : M *ᵥ (fun _ => 1) = chainLaplacian h *ᵥ (fun _ => 1) := by
    rw [chainLaplacian_row, h0, inv_inv]
    unfold M
    rw [← mulVec_mulVec, hv, ← mulVec_mulVec, hQr, diagonal_mulVec_single, mul_comm]
  change M = chainLaplacian h
  ext i j
  by_cases hij : i = j
  · subst j
    have hi := congrFun hsum i
    simp only [mulVec, dotProduct, mul_one] at hi
    have hc : ∑ j ∈ univ.erase i, M i j = ∑ j ∈ univ.erase i, chainLaplacian h i j := by
      exact sum_congr rfl (fun j hj => ho i j (mem_erase.mp hj).1.symm)
    rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (chainLaplacian h i) (mem_univ i), hc] at hi
    exact add_right_cancel hi
  · exact ho i j hij

/-- The other term in the Schwinger exponential is the terminal current. -/
theorem chain_terminal {Q : Matrix (Fin (n+1)) (Fin (n+1)) ℝ}
    {r h : Fin (n+1) → ℝ} {c₀ : ℝ} (cₙ : ℝ)
    (hr : ∀ i, r i ≠ 0) (hh : ∀ i, h i ≠ 0)
    (heq : diagonal r * Q * diagonal r = chainLaplacian h)
    (h0 : h 0 = (c₀ * r 0)⁻¹) :
    c₀ * cₙ * Q⁻¹ 0 (Fin.last n) = r (Fin.last n) * cₙ := by
  have hc : c₀ ≠ 0 := by
    intro hz
    apply hh 0
    simp [h0, hz]
  rw [chain_green_entry hr hh heq]
  have hs : (∑ k : Fin (n+1) with k ≤ min 0 (Fin.last n), h k) = h 0 := by
    rw [Finset.sum_eq_single 0]
    · intro k hk hne
      have hk0 := (le_min_iff.mp (mem_filter.mp hk).2).1
      exact False.elim (hne (le_antisymm hk0 (Fin.zero_le k)))
    · simp
  rw [hs, h0]
  have hr0 := hr 0
  field_simp

/-- The action of the Green matrix on a load. -/
theorem chain_response (hr : ∀ i, r i ≠ 0) (hh : ∀ i, h i ≠ 0)
    (heq : diagonal r * Q * diagonal r = chainLaplacian h)
    (a : Fin n → ℝ) (i : Fin n) :
    (Q⁻¹ *ᵥ a) i = r i * ∑ k : Fin n with k ≤ i, h k * chainTail r a k := by
  rw [chain_inverse hr hh heq]
  simp only [← mulVec_mulVec, chainTail_mul]
  rw [mulVec_diagonal, mulVec, dotProduct, sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [mulVec_diagonal]
  simp [chainSum, ite_mul]

/-- The integrated current equation. The row sums and the left-boundary load
are explicit hypotheses, so the coincident endpoints for a single site are allowed. -/
theorem chain_reciprocal {Q : Matrix (Fin (n+1)) (Fin (n+1)) ℝ}
    {r h a b : Fin (n+1) → ℝ} {c₀ cₙ : ℝ}
    (hr : ∀ i, r i ≠ 0) (hh : ∀ i, h i ≠ 0)
    (heq : diagonal r * Q * diagonal r = chainLaplacian h)
    (hQr : Q *ᵥ r = Pi.single 0 c₀)
    (hrows : Q *ᵥ (fun _ => 1) = Pi.single 0 c₀ + (a + b + Pi.single (Fin.last n) cₙ))
    (i : Fin (n+1)) :
    (r i)⁻¹ = 1 + ∑ k : Fin (n+1) with k ≤ i,
      h k * (chainTail r a k + chainTail r b k + r (Fin.last n) * cₙ) := by
  have hu : IsUnit Q.det := by
    rw [chain_det hr heq, isUnit_iff_ne_zero]
    exact prod_ne_zero_iff.mpr (fun k _ =>
      div_ne_zero (pow_ne_zero _ (inv_ne_zero (hr k))) (hh k))
  have ht (k : Fin (n+1)) :
      chainTail r (a + b + Pi.single (Fin.last n) cₙ) k =
        chainTail r a k + chainTail r b k + r (Fin.last n) * cₙ := by
    simp [chainTail, Pi.single_apply, mul_add, sum_add_distrib, mul_ite, Fin.le_last]
  rw [← hQr] at hrows
  have hi := congrArg (fun v => Q⁻¹ *ᵥ v) hrows
  dsimp only at hi
  rw [mulVec_add, mulVec_mulVec, nonsing_inv_mul Q hu, one_mulVec, mulVec_mulVec _ _ Q,
    nonsing_inv_mul Q hu, one_mulVec] at hi
  have hj := congrFun hi i
  simp only [Pi.add_apply, chain_response hr hh heq, ht] at hj
  apply mul_left_cancel₀ (hr i)
  rw [mul_inv_cancel₀ (hr i), mul_add, mul_one]
  exact hj

/-- The scalar substitution producing the denominator H in (2).
Here t k = h k A k B k and u k = τ / A k, v k = τ / B k. -/
theorem chain_denominator {A B h : Fin n → ℝ} {R τ : ℝ} {i : Fin n}
    (hA : ∀ k, A k ≠ 0) (hB : ∀ k, B k ≠ 0)
    (hR : R = 1 + ∑ k : Fin n with k ≤ i, h k * (A k + B k + τ)) :
    τ * R = τ + ∑ k : Fin n with k ≤ i, h k * A k * B k *
      (τ / A k + τ / B k + τ / A k * (τ / B k)) := by
  rw [hR, mul_add, mul_one, Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro k _
  have ha := hA k
  have hb := hB k
  field_simp
  ring

/-- A discrete minimum principle using strictly positive row sums. -/
theorem chain_nonneg (hoff : ∀ i j, i ≠ j → Q i j ≤ 0)
    (hrow : ∀ i, 0 < ∑ j, Q i j)
    (hload : ∀ i, 0 ≤ (Q *ᵥ r) i) (k : Fin n) : 0 ≤ r k := by
  obtain ⟨i, _, hi⟩ := univ.exists_min_image r ⟨k, mem_univ k⟩
  apply le_trans _ (hi k (mem_univ k))
  by_contra! hneg
  have hle : (Q *ᵥ r) i ≤ (∑ j, Q i j) * r i := by
    rw [mulVec, dotProduct, sum_mul]
    apply sum_le_sum
    intro j _
    by_cases hij : i = j
    · subst j
      exact le_rfl
    exact mul_le_mul_of_nonpos_left (hi j (mem_univ j)) (hoff i j hij)
  exact (not_lt_of_ge (le_trans (hload i) hle)) (mul_neg_of_pos_of_neg (hrow i) hneg)

/-- For the same hypotheses every load determines a unique solution. -/
theorem chain_isUnit (hoff : ∀ i j, i ≠ j → Q i j ≤ 0)
    (hrow : ∀ i, 0 < ∑ j, Q i j) : IsUnit Q := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro a b hab
  funext i
  apply le_antisymm
  · exact sub_nonneg.mp (chain_nonneg (r := b - a) hoff hrow
      (fun j => by rw [mulVec_sub, hab, sub_self]; exact le_rfl) i)
  · exact sub_nonneg.mp (chain_nonneg (r := a - b) hoff hrow
      (fun j => by rw [mulVec_sub, hab, sub_self]; exact le_rfl) i)

/-- Positivity propagates along every strictly conducting edge from the left. -/
theorem chain_positive {Q : Matrix (Fin (n+1)) (Fin (n+1)) ℝ}
    {r : Fin (n+1) → ℝ} {c₀ : ℝ}
    (hoff : ∀ i j, i ≠ j → Q i j ≤ 0) (hrow : ∀ i, 0 < ∑ j, Q i j)
    (hedge : ∀ i : Fin n, Q i.succ i.castSucc < 0)
    (hc : 0 < c₀) (hQr : Q *ᵥ r = Pi.single 0 c₀) (i : Fin (n+1)) : 0 < r i := by
  have hn (j) : 0 ≤ (Q *ᵥ r) j := by
    rw [hQr, Pi.single_apply]
    split <;> simp [hc.le]
  have hr := chain_nonneg hoff hrow hn
  have hz (j) (hj : r j = 0) (k) : Q j k * r k ≤ 0 := by
    by_cases he : j = k
    · subst k
      simp [hj]
    exact mul_nonpos_of_nonpos_of_nonneg (hoff j k he) (hr k)
  induction i using Fin.induction with
  | zero =>
    apply lt_of_le_of_ne (hr 0)
    intro he
    have hle : (Q *ᵥ r) 0 ≤ 0 := by
      rw [mulVec, dotProduct]
      exact sum_nonpos (fun k _ => hz 0 he.symm k)
    rw [hQr, Pi.single_eq_same] at hle
    exact (not_lt_of_ge hle) hc
  | succ i ih =>
    apply lt_of_le_of_ne (hr i.succ)
    intro he
    have hlt : (Q *ᵥ r) i.succ < ∑ _ : Fin (n+1), (0 : ℝ) := by
      rw [mulVec, dotProduct]
      exact sum_lt_sum (fun k _ => hz i.succ he.symm k)
        ⟨i.castSucc, mem_univ _, mul_neg_of_neg_of_pos (hedge i) ih⟩
    rw [sum_const_zero] at hlt
    exact (not_lt_of_ge (hn i.succ)) hlt

/-- Combined determinant and Green kernel for the original tridiagonal system.
The diagonal need only give strictly positive row sums, as happens with the
positive external Schwinger parameters. -/
theorem chain_green {Q : Matrix (Fin (n+1)) (Fin (n+1)) ℝ}
    {c : Fin (n+1) → ℝ} (hc : ∀ i, 0 < c i) (hs : Qᵀ = Q)
    (hoff : ∀ i j : Fin (n+1), i < j → Q i j = if j.val = i.val + 1 then -c j else 0)
    (hrow : ∀ i, 0 < ∑ j, Q i j) :
    let r := Q⁻¹ *ᵥ Pi.single 0 (c 0)
    ∀ h : Fin (n+1) → ℝ, h 0 = (c 0 * r 0)⁻¹ →
      (∀ i j : Fin (n+1), j.val = i.val + 1 → h j = (c j * r i * r j)⁻¹) →
      (∀ i, 0 < r i) ∧ (∀ i, 0 < h i) ∧
      Q.det = (∏ i, (r i)⁻¹ ^ 2 / h i) ∧
      ∀ i j, Q⁻¹ i j = r i * r j * ∑ k : Fin (n+1) with k ≤ min i j, h k := by
  intro r h h0 hedge
  have hupper (i j) (hij : i < j) : Q i j ≤ 0 := by
    rw [hoff i j hij]
    split
    · exact neg_nonpos.mpr (hc j).le
    · exact le_rfl
  have hn (i j) (hij : i ≠ j) : Q i j ≤ 0 := by
    rcases lt_or_gt_of_ne hij with hij | hij
    · exact hupper i j hij
    · rw [← hs, transpose_apply]
      exact hupper j i hij
  have hQr : Q *ᵥ r = Pi.single 0 (c 0) := by
    have hu := Q.isUnit_iff_isUnit_det.mp (chain_isUnit hn hrow)
    unfold r
    rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  have hadj (i : Fin n) : Q i.succ i.castSucc < 0 := by
    rw [← hs, transpose_apply, hoff i.castSucc i.succ (Nat.lt_succ_self i.val),
      if_pos (show i.succ.val = i.castSucc.val + 1 from rfl)]
    exact neg_neg_of_pos (hc i.succ)
  have hr := chain_positive hn hrow hadj (hc 0) hQr
  have hh (i) : 0 < h i := by
    cases i using Fin.cases with
    | zero => rw [h0]; exact inv_pos.mpr (mul_pos (hc 0) (hr 0))
    | succ j =>
      rw [hedge j.castSucc j.succ rfl]
      exact inv_pos.mpr (mul_pos (mul_pos (hc _) (hr _)) (hr _))
  have heq := chain_factorization hs hoff hQr h0 hedge
  exact ⟨hr, hh, chain_det (fun i => (hr i).ne') heq,
    chain_green_entry (fun i => (hr i).ne') (fun i => (hh i).ne') heq⟩

end LadderBox
