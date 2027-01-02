/-
Model ID: GPT-6 (exact ID unavailable)
Finite modules over a Noetherian local ring. A denominator may vanish
at z = 0, as long as it is nonzero as a series on the residue field.
-/
import Separated
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

noncomputable section
namespace BKN.Completed
open IsLocalRing

variable (R M : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M]

abbrev depth (n : ℕ) : Submodule R M := maximalIdeal R ^ n • (⊤ : Submodule R M)

theorem separated (x : M) (h : ∀ n, x ∈ depth R M n) : x = 0 :=
  let krull := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := M)
    (maximalIdeal R) (maximalIdeal.isMaximal R).ne_top
  let e : x ∈ ⨅ n : ℕ, (depth R M n) := (Submodule.mem_iInf _).mpr h
  Submodule.mem_bot R |>.mp (krull ▸ e)

def filtration : Separated.Filter R M where
  zero := 0
  plus := (· + ·)
  act := (· • ·)
  atDepth n x := x ∈ depth R M n
  start := fun _ => by simp [depth]
  separated := separated R M
  add n _ _ := (depth R M n).add_mem
  cancelLeft n x y hx h := by simpa using (depth R M n).sub_mem h hx
  cancelRight n x y hy h := by simpa using (depth R M n).sub_mem h hy
  zeroMem n := (depth R M n).zero_mem
  stable n a _ := (depth R M n).smul_mem a


omit [IsNoetherianRing R] [Module.Finite R M] in
theorem invert (r : R) (hr : residue R r ≠ 0) (n : ℕ) (x : M)
    (hx : r • x ∈ depth R M n) : x ∈ depth R M n := by
  obtain ⟨u,rfl⟩ := notMem_maximalIdeal.mp (fun h => hr ((residue_eq_zero_iff _).mpr h))
  have h := (depth R M n).smul_mem (↑u⁻¹ : R) hx
  rwa [←mul_smul, Units.inv_mul, one_smul] at h

omit [IsNoetherianRing R] [Module.Finite R M] in
theorem raise (r : R) (hr : residue R r = 0) (n : ℕ) (x : M)
    (hx : x ∈ depth R M n) : r • x ∈ depth R M (n+1) := by
  have h := Submodule.smul_mem_smul ((residue_eq_zero_iff _).mp hr) hx
  unfold depth at *
  rwa [pow_succ',mul_smul]

variable {R M}

def allowed (d : PowerSeries R) := PowerSeries.map (residue R) d ≠ 0

def entries (d : PowerSeries R) (n : ℕ) := PowerSeries.coeff n d

omit [IsNoetherianRing R] in
theorem first {d : PowerSeries R} (hd : allowed d) :
    ∃ k, residue R (entries d k) ≠ 0 :=
  Classical.byContradiction fun h => hd
    ((PowerSeries.forall_coeff_eq_zero _).mp fun n =>
      (PowerSeries.coeff_map (residue R) n d).trans
        (Classical.byContradiction fun e => h ⟨n,e⟩))

theorem pivot {d : PowerSeries R} (hd : allowed d) :
    ∃ k, ∀ (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M],
      (filtration R M).Pivot (entries d) k := by
  classical
  exact ⟨Nat.find (first hd),fun A _ _ _ =>
    ⟨fun i hi => raise R A (entries d i) (not_not.mp (Nat.find_min (first hd) hi)),
     invert R A _ (Nat.find_spec (first hd))⟩⟩

/-- Cauchy product of a scalar series and a series with module coefficients. -/
def conv (d : PowerSeries R) (x : ℕ → M) (k : ℕ) :=
  ∑ i ∈ Finset.range (k+1), entries d i • x (k-i)

theorem partialSum (f : ℕ → M) : ∀ k, (filtration R M).sum f k = ∑ i ∈ Finset.range k, f i
  | 0 => (Finset.sum_range_zero f).symm
  | k+1 => (congrArg (· + f k) (partialSum f k)).trans (Finset.sum_range_succ f k).symm

theorem conv_eq (d : PowerSeries R) (x : ℕ → M) (k : ℕ) :
    (filtration R M).mul (entries d) x k = conv d x k :=
  partialSum (fun i => entries d i • x (k-i)) (k+1)

theorem noTorsion {d : PowerSeries R} (hd : allowed d) (x : ℕ → M)
    (h : ∀ k, conv d x k = 0) : ∀ i, x i = 0 :=
  let ⟨_,p⟩ := pivot hd
  (filtration R M).injective (p M) (f := x) (fun k => (conv_eq d x k).trans (h k))

omit [IsLocalRing R] [IsNoetherianRing R] in
theorem scalarProduct (d x : PowerSeries R) (k : ℕ) :
    entries (d*x) k = conv d (entries x) k :=
  (PowerSeries.coeff_mul k d x).trans
    (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => entries d i * entries x j) k)

variable {N : Type} [AddCommGroup N] [Module R N] [Module.Finite R N]

/-- The geometric injection may be far from split. We choose preimages
only for points in its range. The computed regular quotient is unique. -/
def diagram (f : M →ₗ[R] N) (hf : Function.Injective f) :
    Separated.Test (filtration R M) (filtration R N)
      (filtration R (N ⧸ LinearMap.range f)) := by
  classical
  let Q := (LinearMap.range f).mkQ
  refine ⟨f,fun _ _ e => hf e,Q,fun x => (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self f x),Function.invFun f,?_, f.map_zero,f.map_add,f.map_smul,Q.map_zero,Q.map_add,Q.map_smul⟩
  intro y hy
  obtain ⟨x,rfl⟩ := LinearMap.mem_range.mp ((Submodule.Quotient.mk_eq_zero _).mp hy)
  rw [Function.leftInverse_invFun hf x]

theorem reflect (f : M →ₗ[R] N) (hf : Function.Injective f) {d : PowerSeries R}
    (hd : allowed d) (x : ℕ → M) (y : ℕ → N) (eq : ∀ k, conv d y k = f (x k)) :
    ∃! z : ℕ → M, (∀ k, f (z k) = y k) ∧ ∀ k, conv d z k = x k :=
  let ⟨_,p⟩ := pivot hd
  let b := diagram f hf
  let r := b.saturate (p _) x y (fun k => (conv_eq d y k).trans (eq k))
  let z := fun i => b.lift (y i)
  ⟨z,⟨r.1,fun k => (conv_eq d z k).symm.trans (r.2 k)⟩,
    fun _ e => funext fun k => hf ((e.1 k).trans (r.1 k).symm)⟩

/-- A denominator in the twist variables alone may be canceled even
at a point where it vanishes. The grading denominator d must remain a
nonzero series on the closed fiber. -/
theorem removeTwist [IsDomain R] {delta : R} (nz : delta ≠ 0)
    {d : PowerSeries R} (hd : allowed d) (p x : PowerSeries R)
    (e : d * p = PowerSeries.C delta * x) :
    ∃ q : PowerSeries R, p = PowerSeries.C delta * q ∧ d * q = x := by
  let f : R →ₗ[R] R := delta • LinearMap.id
  have hf : Function.Injective f := fun _ _ h => mul_left_cancel₀ nz h
  have eq : ∀ k, conv d (entries p) k = f (entries x k) := fun k => (scalarProduct d p k).symm.trans ((congrArg (PowerSeries.coeff k) e).trans (PowerSeries.coeff_C_mul k x delta))
  obtain ⟨z,⟨a,b⟩,_⟩ := reflect f hf hd (entries x) (entries p) eq
  refine ⟨PowerSeries.mk z,PowerSeries.ext (fun k => ?_),PowerSeries.ext (fun k => ?_)⟩
  · rw [PowerSeries.coeff_C_mul,PowerSeries.coeff_mk]
    exact (a k).symm
  have h : entries (PowerSeries.mk z) = z := funext fun n => PowerSeries.coeff_mk n z
  exact (scalarProduct d (PowerSeries.mk z) k).trans ((congrArg (fun t => conv d t k) h).trans (b k))

end BKN.Completed

#print axioms BKN.Completed.separated
#print axioms BKN.Completed.pivot
#print axioms BKN.Completed.noTorsion
#print axioms BKN.Completed.reflect
#print axioms BKN.Completed.removeTwist
