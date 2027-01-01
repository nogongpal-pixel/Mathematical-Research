/-
Model ID: GPT-6 (exact ID unavailable)
Uniformity in the unitary twist torus. See Jacquet.md.
-/
import Generic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Baire.LocallyCompactRegular

noncomputable section
open Filter Topology
namespace BKN.Locality

lemma infiniteArc {U : Set Circle} (ho : IsOpen U) {x : Circle} (hx : x ∈ U) :
    U.Infinite :=
  let f := fun t : ℝ => x * Circle.exp t
  let hf : Continuous f := continuous_const.mul Circle.exp.continuous
  let I := Set.Ioo (-Real.pi) Real.pi
  let S := I ∩ f ⁻¹' U
  let hi : I ∈ 𝓝 (0:ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos
  let hu : f ⁻¹' U ∈ 𝓝 (0:ℝ) := (ho.preimage hf).mem_nhds
    (show f 0 ∈ U by simpa only [f, Circle.exp_zero, mul_one] using hx)
  let hs : S.Infinite := infinite_of_mem_nhds 0 (inter_mem hi hu)
  let hinj : Set.InjOn f S := fun _ ht _ hr he =>
    Circle.argPartialEquiv.symm.injOn
      ⟨ht.1.1,ht.1.2.le⟩ ⟨hr.1.1,hr.1.2.le⟩ (mul_left_cancel he)
  Set.Infinite.mono (s := f '' S) (t := U) (by
    rintro _ ⟨_,ht,rfl⟩
    exact ht.2) (hs.image hinj)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Holding all other parameters fixed, clear the negative powers of
one parameter. The exponent and polynomial may depend on that slice. -/
def LaurentSlices (P : (ι → Circle) → ℂ) : Prop :=
  ∀ (x : ι → Circle) (i : ι), ∃ (k : ℕ) (p : Polynomial ℂ),
    ∀ z : Circle, (z:ℂ)^k * P (Function.update x i z) = p.eval (z:ℂ)

omit [Fintype ι] in
lemma zeroSlice {P : (ι → Circle) → ℂ} (h : LaurentSlices P)
    (x : ι → Circle) (i : ι) (U : Set Circle) (ho : IsOpen U) (hx : x i ∈ U)
    (hz : ∀ z ∈ U, P (Function.update x i z) = 0) (z : Circle) :
    P (Function.update x i z) = 0 :=
  let ⟨k,p,hp⟩ := h x i
  let hi := (infiniteArc ho hx).image Circle.coe_injective.injOn
  let he : p = 0 := p.eq_zero_of_infinite_isRoot
    (Set.Infinite.mono (s := (fun t : Circle => (t:ℂ)) '' U) (by
      rintro _ ⟨t,ht,rfl⟩
      exact (hp t).symm.trans (by rw [hz t ht, mul_zero])) hi)
  (mul_eq_zero.mp ((hp z).trans (by rw [he,Polynomial.eval_zero]))).resolve_left
    (pow_ne_zero k (Circle.coe_ne_zero z))

private def fill (y : ι → Circle) (S : Finset ι) (x : ι → Circle) :=
  fun i => if i ∈ S then y i else x i

lemma denseRow (P : (ι → Circle) → ℂ) (h : LaurentSlices P) (hy : ∃ y, P y ≠ 0) :
    Dense {x | P x ≠ 0} :=
  let ⟨y,hn⟩ := hy
  dense_iff_inter_open.mpr fun U ho ⟨x,hx⟩ =>
    Classical.byContradiction fun H =>
      have hz (S : Finset ι) : ∀ a ∈ U, P (fill y S a) = 0 := by
        induction S using Finset.induction_on with
        | empty =>
          exact fun a ha => by
            simpa [fill] using (Classical.byContradiction fun hne => H ⟨a,ha,hne⟩ : P a = 0)
        | @insert i S hi ih =>
          intro a ha
          let V := (fun z => Function.update a i z) ⁻¹' U
          have hv : IsOpen V := ho.preimage (continuous_const.update i continuous_id)
          have hv' : fill y S a i ∈ V := by simp [V,fill,hi,ha]
          have hz' (z : Circle) (hz : z ∈ V) : P (Function.update (fill y S a) i z) = 0 :=
            have e : Function.update (fill y S a) i z = fill y S (Function.update a i z) := by
              funext j
              by_cases he : j = i
              · subst j; simp [fill,hi]
              · simp [fill,Function.update_of_ne he]
            e.symm ▸ ih _ hz
          have e : fill y (insert i S) a = Function.update (fill y S a) i (y i) := by
            funext j
            by_cases he : j = i
            · subst j; simp [fill]
            · simp [fill, he]
          exact e.symm ▸ zeroSlice h (fill y S a) i V hv hv' hz' (y i)
      let he : fill y Finset.univ x = y := funext fun i => by simp [fill]
      hn (he ▸ hz Finset.univ x hx)

theorem unitaryTail {G : Set (ι → Circle)} (hOpen : IsOpen G) (hDense : Dense G)
    (P : ℕ → (ι → Circle) → ℂ) (hc : ∀ n, Continuous (P n))
    (hp : ∀ n, LaurentSlices (P n))
    (ht : ∀ x ∈ G, ∃ N, ∀ n ≥ N, P n x = 0) :
    ∃ N, ∀ n ≥ N, ∀ x, P n x = 0 :=
  uniformTail hOpen hDense P hc (fun n => denseRow (P n) (hp n)) ht

end BKN.Locality
#print axioms BKN.Locality.unitaryTail
