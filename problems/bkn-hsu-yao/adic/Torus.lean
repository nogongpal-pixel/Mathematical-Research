/-
Model ID: GPT-6 (exact ID unavailable)
Return to the original signed torus exponents and the unshifted variables
X, Y, Z. The input to the spectral test is the explicit additive Haar integral.
-/
import Laurent

noncomputable section
namespace BKN.Five
open Filter Topology

def reindex (e : Expo) : Expo := (e.1, e.1-e.2.1, 2*e.1-e.2.2)

lemma involutive : Function.Involutive reindex :=
  fun ⟨d,m,n⟩ => by simp [reindex]

lemma monomial (u v w : ℂ) (hv : v ≠ 0) (hw : w ≠ 0) (d m n : ℤ) :
    (u*v*w^2)^d * (v⁻¹)^m * (w⁻¹)^n = u^d * v^(d-m) * w^(2*d-n) := by
  rw [zpow_sub₀ hw, zpow_mul w (2:ℤ) d]
  simp only [mul_zpow, inv_zpow, zpow_sub₀ hv,
    zpow_ofNat, div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm]

lemma transport (s : Finset Expo) (p : Expo → ℂ) (u v w : ℂ) (hv : v ≠ 0) (hw : w ≠ 0) :
    laurent s p (u*v*w^2) v⁻¹ w⁻¹ =
      laurent (s.image reindex) (p ∘ reindex) u v w :=
  let h := involutive.injective.injOn (s := (s : Set Expo))
  by
    unfold laurent
    rw [Finset.sum_image h]
    exact Finset.sum_congr rfl fun ⟨d,m,n⟩ _ => by
      simp only [Function.comp_apply, reindex, sub_sub_cancel, mul_assoc]
      simpa only [mul_assoc] using congrArg (p (d,m,n) * ·) (monomial u v w hv hw d m n)

def torusShell (a Y Z : ℂ) (d : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (2*d+1), ∑ l ∈ Finset.range (4*d+1),
    coeff a d k l * Y^((d:ℤ)-k) * Z^(((2*d:ℕ):ℤ)-l)

lemma shellTransport (a u v w : ℂ) (hv : v ≠ 0) (hw : w ≠ 0) (d : ℕ) :
    shell a v w d * u^d = torusShell a v⁻¹ w⁻¹ d * (u*v*w^2)^d := by
  simp only [shell, row, torusShell, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
    have eq := monomial u v w hv hw d ((d:ℤ)-k) (((2*d:ℕ):ℤ)-l)
    have he : 2*(d:ℤ) - (((2*d:ℕ):ℤ)-l) = (l:ℤ) := by omega
    simp only [sub_sub_cancel, he, zpow_natCast] at eq
    simpa only [mul_assoc, mul_left_comm, mul_comm] using
      congrArg (coeff a d k l * ·) eq.symm

def rootFactor (X Y Z : ℂ) (m n : ℤ) : ℂ := 1 - X * Y^m * Z^n

def inverseL (X Y Z : ℂ) : ℂ :=
  rootFactor X Y Z 1 0 * rootFactor X Y Z 0 2 * rootFactor X Y Z 0 1 *
  rootFactor X Y Z 0 0 * rootFactor X Y Z 0 (-1) * rootFactor X Y Z 0 (-2) *
  rootFactor X Y Z 0 0 * rootFactor X Y Z (-1) 0

lemma inverseTransport (u v w : ℂ) (hv : v ≠ 0) (hw : w ≠ 0) :
    inverseL (u*v*w^2) v⁻¹ w⁻¹ = polynomial u v w :=
  let eq (m n : ℤ) : rootFactor (u*v*w^2) v⁻¹ w⁻¹ m n =
      1 - u * v^((1:ℤ)-m) * w^((2:ℤ)-n) :=
    congrArg (1 - ·) (by simpa only [zpow_one, mul_one] using monomial u v w hv hw 1 m n)
  by
    simp only [inverseL, eq, polynomial, binom]
    norm_num [mul_comm, mul_assoc, mul_left_comm]
    exact .inl (.inl rfl)

def TorusTest (a : ℂ) (P : ℂ → ℂ → ℂ → ℂ) : Prop :=
  ∃ (s : Finset Expo) (p : Expo → ℂ),
    ∀ Y Z : ℂ, Y ≠ 0 → Z ≠ 0 → ∀ᶠ X : ℂ in 𝓝[≠] 0,
      ∃ z : ℂ, HasSum (fun d => torusShell a Y Z d * X^d) z ∧
        z * P X Y Z = laurent s p X Y Z

lemma transfer {a : ℂ} {P Q : ℂ → ℂ → ℂ → ℂ}
    (h : TorusTest a P)
    (hh : ∀ u v w : ℂ, v ≠ 0 → w ≠ 0 → P (u*v*w^2) v⁻¹ w⁻¹ = Q u v w) :
    IsLaurent a Q :=
  let ⟨s,p,H⟩ := h
  ⟨s.image reindex, p ∘ reindex, fun v w hv hw =>
    let hn : ∀ᶠ u : ℂ in 𝓝[≠] 0, u ≠ 0 := eventually_mem_nhdsWithin
    let lim : Tendsto (fun u : ℂ => u*v*w^2) (𝓝[≠] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds
        (by simpa only [zero_mul, id_eq] using ((tendsto_id (α := ℂ) (x := 𝓝 0)).mul_const v).mul_const (w^2)),
        hn.mono fun _ hu => mul_ne_zero (mul_ne_zero hu hv) (pow_ne_zero _ hw)⟩
    (lim.eventually (H _ _ (inv_ne_zero hv) (inv_ne_zero hw))).mono fun u ⟨z,hs,he⟩ =>
      ⟨z, hs.congr_fun (shellTransport a u v w hv hw),
       (congrArg (z * ·) (hh u v w hv hw).symm).trans ((he).trans (transport s p u v w hv hw))⟩⟩

theorem noTorusTest (a : ℂ) (ha : a ≠ 0) :
    ¬ (TorusTest a inverseL ∨ TorusTest a (fun _ _ _ => 1)) :=
  fun h => noLaurent a ha (h.imp (fun h₁ => transfer h₁ inverseTransport)
    (fun h₂ => transfer h₂ (fun _ _ _ _ _ => rfl)))

end BKN.Five
#print axioms BKN.Five.noTorusTest
