/-
Model ID: GPT-6 (exact ID unavailable)
A common Euler product clears first derivatives. There is no localization:
work in a module, e.g. formal Laurent series modulo Laurent polynomials.
-/
import TwoFaces

noncomputable section
namespace BKN.FirstOrder
open Finset Module

variable {A I R M : Type} [Fintype A] [DecidableEq A] [Fintype I]
    [CommRing R] [Algebra ℂ R] [AddCommGroup M] [Module R M]

def euler (z : A → R) (m : A → ℕ) : R := ∏ a, z a ^ m a

def lower (m : A → ℕ) (a b : A) := if b = a then m b - 1 else m b

/-- Each term has a scalar trace, the derivative of that eigenvalue,
and the Euler product with that one factor removed. -/
def variation (z dz : A → R) (m : A → ℕ) (t : A → ℂ) : R :=
  ∑ a, algebraMap ℂ R (t a) * dz a * euler z (lower m a)

omit [Algebra ℂ R] [DecidableEq A] in
lemma extend (z : A → R) (u v w : A → ℕ) (h : ∀ a, u a + v a = w a) :
    euler z u * euler z v = euler z w := by
  unfold euler
  rw [← Finset.prod_mul_distrib]
  simp only [← pow_add, h]

theorem clear (z dz : A → R) (m : A → ℕ) (n : I → A → ℕ)
    (t : I → A → ℂ) (F : M) (G : I → M)
    (le : ∀ i a, n i a ≤ m a) (absent : ∀ i a, n i a = 0 → t i a = 0)
    (res : ∀ a, (∀ i, n i a = m a) → (∑ i, t i a) = 0)
    (base : ∀ i, euler z (n i) • F = 0)
    (jet : ∀ i, euler z (n i) • G i + variation z dz (n i) (t i) • F = 0) :
    euler z m • (∑ i, G i) = 0 := by
  let d (i : I) := fun a => m a - n i a
  have prod : ∀ i, euler z (d i) * euler z (n i) = euler z m :=
    fun i => extend z _ _ _ fun a => Nat.sub_add_cancel (le i a)
  have derivative : ∀ i, euler z (d i) * variation z dz (n i) (t i) =
      variation z dz m (t i) := by
    intro i
    unfold variation
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro a _
    by_cases zero : n i a = 0
    · simp [absent i a zero]
    rw [mul_left_comm]
    congr 1
    apply extend
    intro b
    have lb := le i b
    by_cases hba : b = a
    · subst b
      simp [d, lower]
      omega
    simp only [d, lower, if_neg hba, Nat.sub_add_cancel lb]
  have kill : ∀ i, euler z m • G i + variation z dz m (t i) • F = 0 := by
    intro i
    rw [← prod i, ← derivative i, mul_smul, mul_smul, ← smul_add, jet, smul_zero]
  have vanish : (∑ i, variation z dz m (t i)) • F = 0 := by
    unfold variation
    rw [Finset.sum_comm, Finset.sum_smul]
    refine Finset.sum_eq_zero ?_
    intro a _
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← map_sum]
    by_cases same : ∀ i, n i a = m a
    · simp [res a same]
    obtain ⟨i, hi⟩ := not_forall.mp same
    have gap : ∀ b, n i b ≤ lower m a b := by
      intro b
      have hb := le i b
      unfold lower
      split
      · subst b
        omega
      exact hb
    have div := extend z (fun b => lower m a b - n i b) (n i) (lower m a)
      (fun b => Nat.sub_add_cancel (gap b))
    simp only [← div, mul_smul, base, smul_zero]
  have sum := Finset.sum_eq_zero (s := Finset.univ) (fun i _ => kill i)
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.sum_smul, vanish, add_zero] at sum
  exact sum

variable {W : A → I → Type} [∀ a i, AddCommGroup (W a i)]
    [∀ a i, Module ℂ (W a i)] [∀ a i, FiniteDimensional ℂ (W a i)]
variable {V : A → Type} [∀ a, AddCommGroup (V a)] [∀ a, Module ℂ (V a)]
    [∀ a, FiniteDimensional ℂ (V a)] {U : Type} [AddCommGroup U] [Module ℂ U]

/-- The datum needed at a root of full common multiplicity.
The maps on V and on the intermediate kernels must intertwine. -/
structure Comparison (X Y : Type) [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] (P : I → Type) [∀ i, AddCommGroup (P i)]
    [∀ i, Module ℂ (P i)] (d : ∀ i, Module.End ℂ (P i)) (k : ℕ) where
  N : X →ₗ[ℂ] Y
  N' : I → X →ₗ[ℂ] Y
  b : Module.End ℂ X
  b' : Module.End ℂ X
  T : ∀ i, P i →ₗ[ℂ] X
  v : I → Module.End ℂ X
  c : ℂ
  rank : finrank ℂ (LinearMap.ker N) = k
  left : k ≤ finrank ℂ (LinearMap.ker N ⊓ LinearMap.ker b : Submodule ℂ X)
  right : k ≤ finrank ℂ (LinearMap.ker N ⊓ LinearMap.ker b' : Submodule ℂ X)
  same : ∀ i, finrank ℂ (LinearMap.ker (N' i)) ≤ k
  outer : ∀ i x, b' x = 0 → N' i x = N x
  inj : ∀ i, Function.Injective (T i)
  inside : ∀ i x, N' i (T i x) = 0
  transport : ∀ i x, T i (d i x) = v i (T i x)
  tangent : ∑ i, v i = c • (b - b')

/-- The jet bound with geometric inputs only at the saturated roots. -/
theorem comparison (z dz : A → R) (m : A → ℕ)
    (d : ∀ a i, Module.End ℂ (W a i)) (F : M) (G : I → M)
    (le : ∀ i a, finrank ℂ (W a i) ≤ m a)
    (comp : ∀ a, (∀ i, finrank ℂ (W a i) = m a) →
      Nonempty (Comparison (V a) U (W a) (d a) (m a)))
    (base : ∀ i, euler z (fun a => finrank ℂ (W a i)) • F = 0)
    (jet : ∀ i, euler z (fun a => finrank ℂ (W a i)) • G i +
      variation z dz (fun a => finrank ℂ (W a i))
        (fun a => LinearMap.trace ℂ (W a i) (d a i)) • F = 0) :
    euler z m • (∑ i, G i) = 0 := by
  refine clear z dz m (fun i a => finrank ℂ (W a i))
    (fun i a => LinearMap.trace ℂ (W a i) (d a i)) F G le ?_ ?_ base jet
  · intro i a h
    letI : Subsingleton (W a i) := Module.finrank_zero_iff.mp h
    have z0 : d a i = 0 := LinearMap.ext (fun _ => Subsingleton.elim _ _)
    simp only [z0, map_zero]
  intro a hs
  obtain ⟨q⟩ := comp a hs
  exact BKN.TwoFaces.cancel q.N q.N' q.b q.b' q.T (d a) q.v
    (q.rank.trans_le q.left) (q.rank.trans_le q.right)
    (fun i => (q.same i).trans_eq q.rank.symm) q.outer
    (fun i => (q.rank.trans (hs i).symm).le) q.inj q.inside q.transport q.c q.tangent

end BKN.FirstOrder

#print axioms BKN.FirstOrder.clear
#print axioms BKN.FirstOrder.comparison
