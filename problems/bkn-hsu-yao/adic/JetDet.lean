/-
Model ID: GPT-6 (exact ID unavailable)
First variation of the actual determinant of a matrix over the dual numbers.
No choice of eigenbasis for the infinitesimal endomorphism is required.
-/
import FirstOrder
import Mathlib.Algebra.DualNumber

noncomputable section
namespace BKN.FirstOrder
open Finset Module
open scoped DualNumber
variable {A I R M : Type} [Fintype A] [DecidableEq A] [Fintype I]
    [CommRing R] [Algebra ℂ R] [AddCommGroup M] [Module R M]

omit [Algebra ℂ R] [Fintype A] [DecidableEq A] in
lemma product_fst (s : Finset A) (f : A → R[ε]) :
    (∏ a ∈ s, f a).fst = ∏ a ∈ s, (f a).fst :=
  map_prod (TrivSqZeroExt.fstHom R R R) f s

omit [Algebra ℂ R] [Fintype A] in
lemma product_snd (s : Finset A) (f : A → R[ε]) :
    (∏ a ∈ s, f a).snd = ∑ a ∈ s, (f a).snd * ∏ b ∈ s.erase a, (f b).fst := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, DualNumber.snd_mul, ih, product_fst, Finset.sum_insert ha,
      Finset.erase_insert ha, add_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro b hb
    rw [Finset.erase_insert_of_ne (ne_of_mem_of_not_mem hb ha).symm,
      Finset.prod_insert (Finset.notMem_mono (Finset.erase_subset _ _) ha), mul_left_comm]

def deform (z dz : R) (D : Matrix A A ℂ) : Matrix A A R[ε] :=
  Matrix.of fun i j => ⟨if i = j then z else 0, algebraMap ℂ R (D i j) * dz⟩

omit [Algebra ℂ R] in
theorem det_by_diagonal (D : Matrix A A R[ε])
    (off : ∀ i j, i ≠ j → (D i j).fst = 0) :
    D.det = ∏ i, D i i := by
  rw [Matrix.det_apply, Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _)]
  · simp
  intro σ _ hs
  obtain ⟨i,hi⟩ := DFunLike.ne_iff.mp hs
  change σ i ≠ i at hi
  have next : σ (σ i) ≠ σ i := σ.injective.ne hi
  have hj : σ i ∈ (univ : Finset A).erase i := Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩
  have zero : D (σ i) i * D (σ (σ i)) (σ i) = 0 := by
    apply TrivSqZeroExt.ext
    · rw [TrivSqZeroExt.fst_mul, off _ _ hi, zero_mul, TrivSqZeroExt.fst_zero]
    rw [DualNumber.snd_mul, off _ _ hi, off _ _ next, zero_mul, mul_zero, add_zero,
      TrivSqZeroExt.snd_zero]
  rw [← Finset.mul_prod_erase univ (fun j => D (σ j) j) (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => D (σ j) j) hj, ← mul_assoc, zero, zero_mul, smul_zero]

theorem det_deform (z dz : R) (D : Matrix A A ℂ) :
    (deform z dz D).det = (⟨z ^ Fintype.card A,
      algebraMap ℂ R D.trace * dz * z ^ (Fintype.card A - 1)⟩ : R[ε]) := by
  have off : ∀ i j, i ≠ j → (deform z dz D i j).fst = 0 :=
    fun i j hn => if_neg hn
  rw [det_by_diagonal _ off]
  apply TrivSqZeroExt.ext
  · rw [product_fst]
    simp [deform]
  rw [product_snd]
  simp [deform, Finset.card_erase_of_mem, Matrix.trace, Finset.sum_mul]

omit [Algebra ℂ R] in
lemma lower_prod (z : A → R) (m : A → ℕ) (a : A) :
    euler z (lower m a) =
      z a ^ (m a - 1) * ∏ b ∈ Finset.univ.erase a, z b ^ m b := by
  unfold euler
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
  congr 1
  · simp [lower]
  refine Finset.prod_congr rfl ?_
  intro b hb
  simp [lower, (Finset.mem_erase.mp hb).1]

variable {P : A → Type} [∀ a, AddCommGroup (P a)] [∀ a, Module ℂ (P a)]
    [∀ a, FiniteDimensional ℂ (P a)]

def detJet (z dz : A → R) (d : ∀ a, Module.End ℂ (P a)) : R[ε] :=
  ∏ a, (deform (z a) (dz a) (LinearMap.toMatrix (finBasis ℂ (P a))
    (finBasis ℂ (P a)) (d a))).det

theorem detJet_eq (z dz : A → R) (d : ∀ a, Module.End ℂ (P a)) :
    detJet z dz d =
      (⟨euler z (fun a => finrank ℂ (P a)), variation z dz (fun a => finrank ℂ (P a))
        (fun a => LinearMap.trace ℂ (P a) (d a))⟩ : R[ε]) := by
  unfold detJet
  simp only [det_deform, Fintype.card_fin, ← LinearMap.trace_eq_matrix_trace]
  apply TrivSqZeroExt.ext
  · exact product_fst _ _
  rw [product_snd]
  simp [variation, lower_prod, mul_assoc]

variable {W : A → I → Type} [∀ a i, AddCommGroup (W a i)]
    [∀ a i, Module ℂ (W a i)] [∀ a i, FiniteDimensional ℂ (W a i)]
variable {V : A → Type} [∀ a, AddCommGroup (V a)] [∀ a, Module ℂ (V a)]
    [∀ a, FiniteDimensional ℂ (V a)] {U : Type} [AddCommGroup U] [Module ℂ U]

/-- The pair of coefficient identities in the quotient module. -/
def Kills (D : R[ε]) (F G : M) : Prop :=
  D.fst • F = 0 ∧ D.fst • G + D.snd • F = 0

/-- At each eigenvalue the multiplicities are actual kernel dimensions.
Use the two-face comparison only in the case of full common multiplicity.
Each tangent test is for the determinant over the dual numbers. -/
theorem det_bound (z dz : A → R) (m : A → ℕ)
    (d : ∀ a i, Module.End ℂ (W a i)) (F : M) (G : I → M)
    (hne : Nonempty I)
    (le : ∀ i a, finrank ℂ (W a i) ≤ m a)
    (comp : ∀ a, (∀ i, finrank ℂ (W a i) = m a) →
      Nonempty (Comparison (V a) U (W a) (d a) (m a)))
    (jets : ∀ i, Kills
      (detJet (P := fun a => W a i) z dz (fun a => d a i)) F (G i)) :
    euler z m • F = 0 ∧ euler z m • (∑ i, G i) = 0 := by
  simp [Kills, detJet_eq] at jets
  refine ⟨?_, comparison z dz m d F G le comp (fun i => (jets i).1)
    (fun i => (jets i).2)⟩
  obtain ⟨i⟩ := hne
  have eq := extend z (fun a => m a - finrank ℂ (W a i))
    (fun a => finrank ℂ (W a i)) m (fun a => Nat.sub_add_cancel (le i a))
  rw [← eq, mul_smul, (jets i).1, smul_zero]

end BKN.FirstOrder

#print axioms BKN.FirstOrder.product_snd
#print axioms BKN.FirstOrder.det_by_diagonal
#print axioms BKN.FirstOrder.det_deform
#print axioms BKN.FirstOrder.detJet_eq
#print axioms BKN.FirstOrder.det_bound
