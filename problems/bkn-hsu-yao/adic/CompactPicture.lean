/-
Model ID: GPT-6 (exact ID unavailable)
The full split torus of the Borel of G. Extend compact-picture vectors by
normalized induction, then recover any family satisfying covariance and
the prescribed compact restrictions. No assumption about a global section
of the quotient map is required.
-/
import MinimalLevi
noncomputable section
namespace BKN.Five.HY
open Filter Topology

abbrev T := Fˣ × Fˣ × Fˣ
abbrev Datum := T →* ℂˣ
abbrev Parameter := ℂˣ × ℂˣ × ℂˣ

def UnitarySmooth (τ : Datum) : Prop :=
  (∀ a, ‖(τ a : ℂ)‖ = 1) ∧ ∀ᶠ a in 𝓝 (1 : T), τ a = 1

def inflate (ω : UnitDatum) : Datum := ω.comp (MonoidHom.fst _ _)

theorem inflate_valid {ω : UnitDatum} (h : AllowedDatum ω) : UnitarySmooth (inflate ω) :=
  ⟨fun a => h.1 a.1, (continuous_fst.tendsto (1:T)).eventually h.2.1⟩

/-- On upper triangular SL₂ the upper left entry is a unit of the field. -/
lemma diagonal_ne (A : SL) (h : A 1 0 = 0) : A 0 0 ≠ 0 := by
  have hd := A.det_coe
  rw [Matrix.det_fin_two,h,mul_zero,sub_zero] at hd
  exact left_ne_zero_of_mul_eq_one hd

def diagUnit (A : SL) (h : A 1 0 = 0) : Fˣ := Units.mk0 _ (diagonal_ne A h)

lemma integral_diagonal (A : SL) (h : A 1 0 = 0) (hk : good A) :
    (A 0 0).valuation = 0 := by
  have ha : ‖A 0 0‖ ≤ 1 := by simpa using hk.1 0 0
  have hb : ‖A 1 1‖ ≤ 1 := by simpa using hk.1 1 1
  have hd := A.det_coe
  rw [Matrix.det_fin_two,h,mul_zero,sub_zero] at hd
  have he : ‖A 0 0‖ = 1 := le_antisymm ha <| by
    calc
      1 = ‖A 0 0‖ * ‖A 1 1‖ := by rw [← norm_mul, hd, norm_one]
      _ ≤ ‖A 0 0‖ := mul_le_of_le_one_right (norm_nonneg _) hb
  exact (zdegree (diagUnit A h)).symm.trans (unitDegree _ he)

/-- Functions are used only on K. The first clause is local constancy
on K. The second is equivariance under the intersection of B and K. -/
def CompactVector (τ : Datum) (v : G → ℂ) : Prop :=
  (∀ k, K k → ∀ᶠ l in 𝓝 k, K l → v l = v k) ∧
  ∀ (z : Fˣ) (A B : SL) (k : G) (ha : A 1 0 = 0) (hb : B 1 0 = 0),
    K (z,A,B) → K k →
      v ((z,A,B)*k) = (τ (z,diagUnit A ha,diagUnit B hb) : ℂ) * v k

lemma mult_at_one (ω : UnitDatum) (z : Fˣ) (A B : SL) (ha : A 1 0 = 0)
    (hb : B 1 0 = 0) (hk : K (z,A,B)) :
    sectionMultiplier ω 1 1 1 z A B = (ω z : ℂ) := by
  simp [sectionMultiplier, integral_diagonal A ha hk.2.1, integral_diagonal B hb hk.2.2]

theorem compact_pair {ω : UnitDatum} {V W : SectionFamily} (h : AdmissiblePair ω V W) :
    CompactVector (inflate ω) (V 1 1 1) ∧ CompactVector (inflate ω)⁻¹ (W 1 1 1) := by
  obtain ⟨he,_,hc⟩ := h 1 1 1 one_ne_zero one_ne_zero one_ne_zero
  refine ⟨⟨fun k _ => (hc k).mono fun _ e _ => e.1, ?_⟩,
    ⟨fun k _ => (hc k).mono fun _ e _ => e.2, ?_⟩⟩
  · intro z A B k ha hb hk _
    rw [(he z A B k ha hb).1,mult_at_one ω z A B ha hb hk]
    rfl
  · intro z A B k ha hb hk _
    rw [(he z A B k ha hb).2, inv_one,mult_at_one ω⁻¹ z A B ha hb hk]
    rfl

/-- Iwasawa coordinates with the central coordinate entirely in the torus. -/
structure BK (g : G) where
  i : ℤ
  j : ℤ
  x : F
  y : F
  k : G
  hk : K k
  eqn : g = (g.1,triangular i x,triangular j y) * k

theorem exists_BK (g : G) : Nonempty (BK g) := by
  obtain ⟨_,p,u,k,hk,he⟩ := decomp (1,g.2) (by simp)
  refine ⟨⟨p.1,p.2,u.1,u.2,(1,k.2),⟨kOne.1,hk.2⟩,?_⟩⟩
  refine Prod.ext (mul_one g.1).symm ?_
  have he2 := congrArg Prod.snd he
  exact he2

def chooseBK (g : G) : BK g := Classical.choice (exists_BK g)

def extendAt (τ : Datum) (q : Parameter) (v : G → ℂ) (g : G) (b : BK g) : ℂ :=
  (τ (g.1,uniformizer ^ b.i,uniformizer ^ b.j) : ℂ) *
    ((5:ℂ)^(-(b.i+b.j)) * (q.1:ℂ)^(g.1:F).valuation *
      (q.2.1:ℂ)^b.i * (q.2.2:ℂ)^b.j) * v b.k

def extend (τ : Datum) (q : Parameter) (v : G → ℂ) (g : G) : ℂ :=
  extendAt τ q v g (chooseBK g)

lemma tri_val (i : ℤ) (x : F) : ((triangular i x) 0 0).valuation = i := by
  change ((5:F)^i).valuation = i
  rw [Padic.valuation_zpow]
  simp

theorem extend_any {ω : UnitDatum} {V W : SectionFamily} (h : AdmissiblePair ω V W)
    (q : Parameter) (g : G) (b : BK g) :
    extendAt (inflate ω) q (V 1 1 1) g b = V q.1 q.2.1 q.2.2 g ∧
    extendAt (inflate ω)⁻¹ q⁻¹ (W 1 1 1) g b = W q.1 q.2.1 q.2.2 g := by
  obtain ⟨he,hk,_⟩ := h _ _ _ q.1.ne_zero q.2.1.ne_zero q.2.2.ne_zero
  have hv := he g.1 (triangular b.i b.x) (triangular b.j b.y) b.k rfl rfl
  rw [← b.eqn,(hk _ b.hk).1,(hk _ b.hk).2] at hv
  simp only [sectionMultiplier, tri_val] at hv
  constructor
  · exact hv.1.symm
  · simpa only [extendAt, Prod.fst_inv, Prod.snd_inv, Units.val_inv_eq_inv_val,
      MonoidHom.inv_apply, inflate, MonoidHom.comp_apply, MonoidHom.coe_fst] using hv.2.symm

end BKN.Five.HY
#print axioms BKN.Five.HY.compact_pair
#print axioms BKN.Five.HY.extend_any
