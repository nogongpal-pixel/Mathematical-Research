/-
Model ID: GPT-6 (exact ID unavailable)
Smooth compact-picture sections for the normalized principal series and its dual.
-/
import ScalarTest
noncomputable section
namespace BKN.Five
open Filter Topology

/-- The factor for left translation by a central element and two upper
triangular matrices. The power of 5 is the half modular character. -/
def sectionMultiplier (ω : Fˣ →* ℂˣ) (X Y Z : ℂ) (z : Fˣ) (A B : SL) : ℂ :=
  (ω z : ℂ) * ((5:ℂ)^(-((A 0 0).valuation + (B 0 0).valuation)) *
    X^(z:F).valuation * Y^(A 0 0).valuation * Z^(B 0 0).valuation)

/-- A pair of locally constant normalized induced sections with dual
parameters, each coming from fixed vectors in the compact picture. -/
def AdmissiblePair (ω : Fˣ →* ℂˣ) (V W : ℂ → ℂ → ℂ → G → ℂ) : Prop :=
  ∀ X Y Z : ℂ, X ≠ 0 → Y ≠ 0 → Z ≠ 0 →
    (∀ (z : Fˣ) (A B : SL) (g : G), A 1 0 = 0 → B 1 0 = 0 →
      V X Y Z ((z,A,B)*g) = sectionMultiplier ω X Y Z z A B * V X Y Z g ∧
      W X Y Z ((z,A,B)*g) = sectionMultiplier ω⁻¹ X⁻¹ Y⁻¹ Z⁻¹ z A B * W X Y Z g) ∧
    (∀ k : G, K k → V X Y Z k = V 1 1 1 k ∧ W X Y Z k = W 1 1 1 k) ∧
    (∀ g : G, ∀ᶠ g' in 𝓝 g, V X Y Z g' = V X Y Z g ∧ W X Y Z g' = W X Y Z g)

lemma section_degree (g : G) : degree g = (g.1 : F).valuation := by
  have h : ‖(g.1 : F)‖ = (5:ℝ)^(-(g.1 : F).valuation) := by
    simpa only [Nat.cast_ofNat] using Padic.norm_eq_zpow_neg_valuation g.1.ne_zero
  rw [degree, h, logFive_pow, neg_neg]

private lemma section_degree_mul (g k : G) : degree (g*k) = degree g + degree k := by
  rw [section_degree, section_degree, section_degree, Prod.fst_mul, Units.val_mul,
    Padic.valuation_mul g.1.ne_zero k.1.ne_zero]

private lemma degree_of_K (k : G) (hk : K k) : degree k = 0 := by
  have he : degree (1:G) = 0 := by rw [section_degree]; exact Padic.valuation_one
  simpa only [one_mul, he] using degree_right 1 k hk

private lemma section_unit_mul (χ : Character) (g k : G) :
    unitPart χ (g*k) = unitPart χ g * unitPart χ k := by
  rw [unitPart, unitPart, unitPart, map_mul, section_degree_mul, zpow_add, div_mul_div_comm]

def inducing (χ : Character) : Fˣ →* ℂˣ where
  toFun z := (unitPart χ (z,1,1))⁻¹
  map_one' := by
    change (unitPart χ 1)⁻¹ = 1
    rw [unitPart, degree_of_K _ kOne, map_one, zpow_zero, div_one, inv_one]
  map_mul' z z' := by
    have he : (z*z', (1 : SL), (1 : SL)) = ((z,1,1) : G) * (z',1,1) := by simp
    rw [he, section_unit_mul, mul_inv]

lemma inducing_apply (χ : Character) (z : Fˣ) :
    inducing χ z = (unitPart χ (z,1,1))⁻¹ := rfl

def vSection (χ : Character) (X Y Z : ℂ) (g : G) : ℂ :=
  ((unitPart χ g)⁻¹ : ℂˣ) * spherical X Y Z g

def wSection (χ : Character) (X Y Z : ℂ) (g : G) : ℂ :=
  (unitPart χ g : ℂ) * spherical X⁻¹ Y⁻¹ Z⁻¹ g

private lemma induction_at (χ : Character) (g : G) :
    inducing χ g.1 = (unitPart χ g)⁻¹ := by
  rcases g with ⟨z,A,B⟩
  change inducing χ z = (unitPart χ (z,A,B))⁻¹
  rw [inducing_apply, unitPart, unitPart, factors, factors χ z A B]
  rfl

private lemma bottom_pow (A : SL) : bottom A = (5:ℝ)^(exponent A) := by
  obtain ⟨d,i,p,k,hk,he⟩ := decomp (1,A,1) (by simp)
  have e : A = triangular i.1 p.1 * k.2.1 := congrArg (fun g : G => g.2.1) he
  have h : bottom A = (5:ℝ)^i.1 := by
    rw [e, bottom_right _ _ hk.2.1]
    change max ‖(0:F)‖ ‖(5:F)^(-i.1)‖ = _
    rw [norm_zero, max_eq_right (norm_nonneg _), diagonalInt, neg_neg]
  rw [exponent, h, logFive_pow]

/-- The lower row is scaled by the inverse of the upper left entry. -/
private lemma exponent_upper (A M : SL) (ha : A 1 0 = 0) :
    exponent (A*M) = (A 0 0).valuation + exponent M := by
  have hdet : A 0 0 * A 1 1 = 1 := by
    have h := A.det_coe
    rw [Matrix.det_fin_two, ha, mul_zero, sub_zero] at h
    exact h
  have ha0 : A 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdet
  have hn : ‖A 1 1‖ = (5:ℝ)^(A 0 0).valuation := by
    rw [eq_inv_of_mul_eq_one_right hdet, norm_inv,
      Padic.norm_eq_zpow_neg_valuation ha0, Nat.cast_ofNat, zpow_neg, inv_inv]
  have h : bottom (A*M) = ‖A 1 1‖ * bottom M := by
    simp only [bottom, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two, ha, zero_mul, zero_add, norm_mul, mul_max_of_nonneg _ _ (norm_nonneg _)]
  rw [exponent, h, hn, bottom_pow M, ← zpow_add₀ (by norm_num : (5:ℝ) ≠ 0), logFive_pow]

private lemma spherical_upper (X Y Z : ℂ) (hx : X ≠ 0) (hy : Y ≠ 0) (hz : Z ≠ 0)
    (z : Fˣ) (A B : SL) (g : G) (ha : A 1 0 = 0) (hb : B 1 0 = 0) :
    spherical X Y Z ((z,A,B)*g) =
      ((5:ℂ)^(-((A 0 0).valuation + (B 0 0).valuation)) *
        X^(z:F).valuation * Y^(A 0 0).valuation * Z^(B 0 0).valuation) *
        spherical X Y Z g := by
  have hd : degree ((z,A,B)*g) = (z:F).valuation + degree g := by
    rw [section_degree_mul, section_degree (z,A,B)]
  have ea : exponent (((z,A,B):G)*g).2.1 = (A 0 0).valuation + exponent g.2.1 :=
    exponent_upper A _ ha
  have eb : exponent (((z,A,B):G)*g).2.2 = (B 0 0).valuation + exponent g.2.2 :=
    exponent_upper B _ hb
  have he (i j m n : ℤ) : -(i+m+(j+n)) = -(i+j) + -(m+n) := by omega
  simp only [spherical, hd, ea, eb, he, zpow_add₀ hx, zpow_add₀ hy, zpow_add₀ hz,
    zpow_add₀ (by norm_num : (5:ℂ) ≠ 0)]
  ac_rfl

private lemma section_covariance (χ : Character) (X Y Z : ℂ)
    (hx : X ≠ 0) (hy : Y ≠ 0) (hz : Z ≠ 0)
    (z : Fˣ) (A B : SL) (g : G) (ha : A 1 0 = 0) (hb : B 1 0 = 0) :
    vSection χ X Y Z ((z,A,B)*g) =
      sectionMultiplier (inducing χ) X Y Z z A B * vSection χ X Y Z g ∧
    wSection χ X Y Z ((z,A,B)*g) =
      sectionMultiplier (inducing χ)⁻¹ X⁻¹ Y⁻¹ Z⁻¹ z A B * wSection χ X Y Z g := by
  have hu : inducing χ z = (unitPart χ (z,A,B))⁻¹ := induction_at χ (z,A,B)
  constructor
  · rw [vSection, vSection, sectionMultiplier, section_unit_mul, mul_inv, Units.val_mul, hu,
      spherical_upper X Y Z hx hy hz z A B g ha hb]
    ac_rfl
  · rw [wSection, wSection, sectionMultiplier, section_unit_mul, Units.val_mul,
      MonoidHom.inv_apply, hu, inv_inv,
      spherical_upper X⁻¹ Y⁻¹ Z⁻¹ (inv_ne_zero hx) (inv_ne_zero hy) (inv_ne_zero hz)
        z A B g ha hb]
    ac_rfl

private lemma spherical_right (X Y Z : ℂ) (g k : G) (hk : K k) :
    spherical X Y Z (g*k) = spherical X Y Z g := by
  have ha : exponent (g*k).2.1 = exponent g.2.1 := congrArg logFive (bottom_right _ _ hk.2.1)
  have hb : exponent (g*k).2.2 = exponent g.2.2 := congrArg logFive (bottom_right _ _ hk.2.2)
  simp only [spherical, ha, hb, degree_right g k hk]

private lemma spherical_on_K (X Y Z : ℂ) (k : G) (hk : K k) :
    spherical X Y Z k = 1 := by
  have h : exponent 1 = 0 := by
    have e : bottom 1 = 1 := by simp [bottom]
    rw [exponent, e, ← zpow_zero (5:ℝ), logFive_pow]
  have h₁ : spherical X Y Z 1 = 1 := by
    have e : degree 1 = 0 := degree_of_K _ kOne
    change (5:ℂ)^(-(exponent 1 + exponent 1)) * X^degree 1 * Y^exponent 1 * Z^exponent 1 = 1
    simp [h, e]
  simpa only [one_mul, h₁] using spherical_right X Y Z 1 k hk

private lemma section_unit_K (χ : Character) (k : G) (hk : K k) :
    unitPart χ k = χ k := by
  rw [unitPart, degree_of_K k hk, zpow_zero, div_one]

/-- The restrictions to the maximal compact are fixed opposite characters. -/
theorem pair_restriction (χ : Character) (X Y Z : ℂ) (k : G) (hk : K k) :
    vSection χ X Y Z k = ((χ k)⁻¹ : ℂˣ) ∧ wSection χ X Y Z k = (χ k : ℂ) := by
  simp only [vSection, wSection, section_unit_K χ k hk, spherical_on_K _ _ _ k hk,
    mul_one, and_self]

/-- A common open right stabilizer exists for the entire parameter family. -/
theorem pair_smooth (χ : Character) (hs : ∀ᶠ g in 𝓝 (1:G), χ g = 1) :
    ∀ᶠ k in 𝓝 (1:G), ∀ (X Y Z : ℂ) (g : G),
      vSection χ X Y Z (g*k) = vSection χ X Y Z g ∧
      wSection χ X Y Z (g*k) = wSection χ X Y Z g := by
  filter_upwards [hs, kOpen.eventually_mem kOne] with k hχ hk
  intro X Y Z g
  have hu : unitPart χ (g*k) = unitPart χ g := by
    rw [section_unit_mul, section_unit_K χ k hk, hχ, mul_one]
  simp only [vSection, wSection, hu, spherical_right _ _ _ g k hk, and_self]

theorem pair_admissible (χ : Character) (hs : ∀ᶠ g in 𝓝 (1:G), χ g = 1) :
    AdmissiblePair (inducing χ) (vSection χ) (wSection χ) := by
  intro X Y Z hx hy hz
  refine ⟨section_covariance χ X Y Z hx hy hz, ?_, ?_⟩
  · intro k hk
    have a := pair_restriction χ X Y Z k hk
    have b := pair_restriction χ 1 1 1 k hk
    exact ⟨a.1.trans b.1.symm, a.2.trans b.2.symm⟩
  · intro g
    have ht : Tendsto (fun h => g⁻¹ * h) (𝓝 g) (𝓝 (1:G)) := by
      simpa only [id_eq, inv_mul_cancel] using
        ((continuous_const (y := g⁻¹)).mul continuous_id).tendsto g
    exact (ht.eventually (pair_smooth χ hs)).mono fun h hh => by
      simpa only [mul_inv_cancel_left] using hh X Y Z g

theorem pair_identity (χ : Character) (X Y Z : ℂ) (g k : G) (hk : K k) :
    vSection χ X Y Z (k*g) * wSection χ X Y Z k = pairAt χ X Y Z g k := by
  rw [(pair_restriction χ X Y Z k hk).2, vSection, pairAt, Units.val_mul]
  ac_rfl

end BKN.Five
#print axioms BKN.Five.pair_admissible
#print axioms BKN.Five.pair_identity
