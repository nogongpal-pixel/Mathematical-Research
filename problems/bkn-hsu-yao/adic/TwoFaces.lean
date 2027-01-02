/-
Model ID: GPT-6 (exact ID unavailable)
Comparison of kernels on two faces and the first-order cancellation.
V is the ambient inertia-fixed Frobenius eigenspace at a single eigenvalue.
Each W i models the kernel for one comparison datum in an intermediate Levi.
-/
import Strict
import Mathlib.LinearAlgebra.Trace

noncomputable section
namespace BKN.TwoFaces
open Module
set_option maxHeartbeats 700000

variable {V U : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup U] [Module ℂ U]
variable {ι : Type} [Fintype ι]
variable {W : ι → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]

/-- The perturbed maps N' agree with N on the second face. Equal
multiplicities on both faces and on the comparison data force all the
transported kernels to coincide. Thus the sum of logarithmic residues
is zero if their infinitesimal actions add up to a face difference. -/
theorem cancel (N : V →ₗ[ℂ] U) (N' : ι → V →ₗ[ℂ] U) (b b' : Module.End ℂ V)
    (T : ∀ i, W i →ₗ[ℂ] V) (d : ∀ i, Module.End ℂ (W i)) (v : ι → Module.End ℂ V)
    (left : finrank ℂ (LinearMap.ker N) ≤
      finrank ℂ (LinearMap.ker N ⊓ LinearMap.ker b : Submodule ℂ V))
    (right : finrank ℂ (LinearMap.ker N) ≤
      finrank ℂ (LinearMap.ker N ⊓ LinearMap.ker b' : Submodule ℂ V))
    (same : ∀ i, finrank ℂ (LinearMap.ker (N' i)) ≤ finrank ℂ (LinearMap.ker N))
    (outer : ∀ i x, b' x = 0 → N' i x = N x)
    (size : ∀ i, finrank ℂ (LinearMap.ker N) ≤ finrank ℂ (W i))
    (inj : ∀ i, Function.Injective (T i))
    (inside : ∀ i x, N' i (T i x) = 0)
    (transport : ∀ i x, T i (d i x) = v i (T i x))
    (c : ℂ) (tangent : ∑ i, v i = c • (b - b')) :
    ∑ i, LinearMap.trace ℂ (W i) (d i) = 0 := by
  have l : LinearMap.ker N ≤ LinearMap.ker b :=
    inf_eq_left.mp (Submodule.eq_of_le_of_finrank_le inf_le_left left)
  have r : LinearMap.ker N ≤ LinearMap.ker b' :=
    inf_eq_left.mp (Submodule.eq_of_le_of_finrank_le inf_le_left right)
  have stable : ∀ i, LinearMap.ker N = LinearMap.ker (N' i) := by
    intro i
    apply Submodule.eq_of_le_of_finrank_le _ (same i)
    intro x hx
    exact LinearMap.mem_ker.mpr ((outer i x (r hx)).trans (LinearMap.mem_ker.mp hx))
  have full : ∀ i, LinearMap.range (T i) = LinearMap.ker N := by
    intro i
    refine Submodule.eq_of_le_of_finrank_le ?_ ((size i).trans_eq
      (LinearMap.finrank_range_of_inj (inj i)).symm)
    rw [stable i]
    rintro _ ⟨x, rfl⟩
    exact LinearMap.mem_ker.mpr (inside i x)
  let e : ∀ i, W i ≃ₗ[ℂ] LinearMap.ker N :=
    fun i => (LinearEquiv.ofInjective (T i) (inj i)).trans (LinearEquiv.ofEq _ _ (full i))
  have coe : ∀ i x, (e i x : V) = T i x := fun _ _ => rfl
  have move : ∀ i (x : LinearMap.ker N), ((e i).conj (d i) x : V) = v i x := by
    intro i x
    change (e i (d i ((e i).symm x)) : V) = _
    rw [coe, transport, ← coe, LinearEquiv.apply_symm_apply]
  have zero : ∑ i, (e i).conj (d i) = 0 := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    simp only [LinearMap.sum_apply, Submodule.coe_sum, move]
    rw [← LinearMap.sum_apply, tangent]
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.mem_ker.mp (l x.2),
      LinearMap.mem_ker.mp (r x.2), sub_self, smul_zero, LinearMap.zero_apply, Submodule.coe_zero]
  have e0 := congrArg (LinearMap.trace ℂ (LinearMap.ker N)) zero
  simpa only [map_sum, LinearMap.trace_conj', map_zero] using e0

end BKN.TwoFaces

#print axioms BKN.TwoFaces.cancel
