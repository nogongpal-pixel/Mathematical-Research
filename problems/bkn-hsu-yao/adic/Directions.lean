/-
Model ID: GPT-6 (exact ID unavailable)
Strict improvement on an apartment and the small-perturbation formulas
for the parabolic and the selected weight spaces.
-/
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

noncomputable section
open Filter Topology
open scoped RealInnerProductSpace
namespace BKN.Directions

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def unit (x : E) := ‖x‖⁻¹ • x

theorem norm_unit {x : E} (hx : x ≠ 0) : ‖unit x‖ = 1 := by
  rw [unit,norm_smul,Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

theorem residual {x u : E} {c : ℝ} (hx : ‖x‖ = 1) (e : ⟪x,u⟫ = c)
    (ne : u ≠ c • x) : 0 < ‖u‖^2 - c^2 := by
  have g : 0 < ‖u - c • x‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne))
  rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm x u,e,norm_smul,hx,Real.norm_eq_abs,mul_one,sq_abs] at g
  linarith

theorem identity {x u v : E} {c : ℝ} (hx : ‖x‖ = 1) (e : ⟪x,u⟫ = c)
    (vx : ⟪v,x⟫ = c) (vu : ⟪v,u⟫ = ‖u‖^2) (t : ℝ) :
    (‖x - t • u‖ * c)^2 - ⟪v,x - t • u⟫^2 =
      t * (‖u‖^2 - c^2) * (2*c-t*‖u‖^2) := by
  rw [mul_pow, norm_sub_sq_real, hx, real_inner_smul_right,e,norm_smul,mul_pow,
    Real.norm_eq_abs,sq_abs,inner_sub_right,real_inner_smul_right,vx,vu]
  ring

theorem improve {x u v : E} {c t : ℝ} (hx : ‖x‖ = 1) (e : ⟪x,u⟫ = c)
    (vx : ⟪v,x⟫ = c) (vu : ⟪v,u⟫ = ‖u‖^2) (ne : u ≠ c • x)
    (hc : 0 < c) (ht : 0 < t) (small : t * ‖u‖^2 < c) :
    x - t • u ≠ 0 ∧ 0 < ⟪v,unit (x - t • u)⟫ ∧ ⟪v,unit (x - t • u)⟫ < c := by
  have hp : 0 < ⟪v,x - t • u⟫ := by
    rw [inner_sub_right,real_inner_smul_right,vx,vu]
    exact sub_pos.mpr small
  have hn : x - t • u ≠ 0 := fun r => ne_of_gt hp ((congrArg (inner ℝ v) r).trans (inner_zero_right _))
  have hn' := norm_pos_iff.mpr hn
  have bound := mul_pos (mul_pos ht (residual hx e ne)) (show 0 < 2*c-t*‖u‖^2 by linarith)
  rw [←identity hx e vx vu t] at bound
  rw [unit,real_inner_smul_right,inv_mul_lt_iff₀ hn']
  refine ⟨hn,mul_pos (inv_pos.mpr hn') hp,?_⟩
  nlinarith [mul_pos hn' hc]

theorem rightPos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin

theorem posNear {f : ℝ → ℝ} (h : Continuous f) (g : 0 < f 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < f t :=
  (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
    (h.tendsto 0)).eventually (eventually_gt_nhds g)

theorem perturb {x u v : E} {c : ℝ} (hx : ‖x‖ = 1) (e : ⟪x,u⟫ = c)
    (vx : ⟪v,x⟫ = c) (vu : ⟪v,u⟫ = ‖u‖^2) (ne : u ≠ c • x) (hc : 0 < c) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
    x - t • u ≠ 0 ∧ 0 < ⟪v,unit (x - t • u)⟫ ∧ ⟪v,unit (x - t • u)⟫ < c :=
  let h := posNear (f := fun t => c - t * ‖u‖^2)
    (continuous_const.sub (continuous_id.mul continuous_const)) (by simpa)
  (rightPos.and h).mono fun _ a =>
    improve hx e vx vu ne hc a.1 (sub_pos.mp a.2)

theorem firstSign (a : ℝ) {f : ℝ → ℝ} (cont : Continuous f) {P : Prop}
    (event : ∀ᶠ t in 𝓝[>] 0, 0 < f t ↔ P) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < a + t*f t ↔ 0 < a ∨ a = 0 ∧ P := by
  rcases lt_trichotomy a 0 with h | h | h
  · have off := posNear (f := fun t => -(a + t*f t)) (continuous_const.add (continuous_id.mul cont)).neg (by simpa)
    filter_upwards [off] with t ht
    simp only [not_lt.mpr h.le,h.ne, false_and, or_self]
    exact iff_false_intro (not_lt.mpr (neg_pos.mp ht).le)
  · filter_upwards [rightPos,event] with t ht he
    rw [h, zero_add,mul_pos_iff_of_pos_left ht,he]
    simp
  have on := posNear (f := fun t => a + t*f t) (continuous_const.add (continuous_id.mul cont)) (by simpa)
  filter_upwards [on] with t ht
  exact iff_of_true ht (.inl h)

def Lex (a b c : ℝ) := 0 < a ∨ a = 0 ∧ (0 < b ∨ b = 0 ∧ 0 < c)

theorem lex (a b c : ℝ) : ∀ᶠ t : ℝ in 𝓝[>] 0,
    0 < a+t*(b+t*c) ↔ Lex a b c :=
  firstSign a (continuous_const.add (continuous_id.mul continuous_const))
    (firstSign b continuous_const (Eventually.of_forall fun _ => Iff.rfl))

theorem root (a b : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, (0 < a-t*b ↔ 0 < a ∨ a = 0 ∧ b < 0) ∧
      (a-t*b < 0 ↔ a < 0 ∨ a = 0 ∧ 0 < b) := by
  have upper := firstSign a (continuous_const (y := -b)) (Eventually.of_forall fun _ => neg_pos)
  have lower := firstSign (-a) (continuous_const (y := b)) (Eventually.of_forall fun _ => Iff.rfl)
  filter_upwards [upper,lower] with t ht hl
  rw [mul_neg,←sub_eq_add_neg] at ht
  rw [show -a+t*b = -(a-t*b) by ring,neg_pos,neg_pos,neg_eq_zero] at hl
  exact ⟨ht,hl⟩

theorem weight (a b k s : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
    (k-t*s-t^2 < a-t*b ↔ k < a ∨ a = k ∧ b ≤ s) ∧
    a-t*b ≠ k-t*s-t^2 := by
  filter_upwards [lex (a-k) (s-b) 1,lex (k-a) (b-s) (-1)] with t hu hd
  rw [show a-k+t*(s-b+t*1) = (a-t*b)-(k-t*s-t^2) by ring,sub_pos] at hu
  rw [show k-a+t*(b-s+t*(-1)) = (k-t*s-t^2)-(a-t*b) by ring,sub_pos] at hd
  simp only [Lex,sub_pos,sub_eq_zero,zero_lt_one,and_true] at hu
  simp only [Lex,sub_pos,sub_eq_zero,not_lt.mpr (neg_nonpos.mpr zero_le_one),and_false,or_false] at hd
  constructor
  · rw [hu]
    exact or_congr_right (and_congr_right fun _ => (or_congr_right eq_comm).trans le_iff_lt_or_eq.symm)
  rcases lt_trichotomy a k with h | h | h
  · exact ne_of_lt (hd.mpr (.inl h))
  · rcases lt_or_ge s b with g | g
    · exact ne_of_lt (hd.mpr (.inr ⟨h.symm,g⟩))
    exact ne_of_gt (hu.mpr (.inr ⟨h,g.lt_or_eq.imp_right Eq.symm⟩))
  exact ne_of_gt (hu.mpr (.inl h))

variable {I J : Type} [Finite I] [Finite J]

/-- Keep both signs for roots to determine their zero sets as well. -/
def Refines (α : I → E →ₗ[ℝ] ℝ) (ω : J → E →ₗ[ℝ] ℝ) (x u y : E) (k s l : ℝ) :=
  (∀ i, (0 < α i y ↔ 0 < α i x ∨ α i x = 0 ∧ α i u < 0) ∧
        (α i y < 0 ↔ α i x < 0 ∨ α i x = 0 ∧ 0 < α i u)) ∧
  (∀ j, (l < ω j y ↔ k < ω j x ∨ ω j x = k ∧ ω j u ≤ s) ∧ ω j y ≠ l)

theorem simultaneous (α : I → E →ₗ[ℝ] ℝ) (ω : J → E →ₗ[ℝ] ℝ) (x u : E) (k s : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Refines α ω x u (x-t • u) k s (k-t*s-t^2) := by
  have hr := eventually_all.mpr (fun i => root (α i x) (α i u))
  have hw := eventually_all.mpr (fun j => weight (ω j x) (ω j u) k s)
  simpa only [Refines, map_sub,map_smul,smul_eq_mul] using hr.and hw

omit [Finite I] [Finite J] in
theorem normalize {α : I → E →ₗ[ℝ] ℝ} {ω : J → E →ₗ[ℝ] ℝ} {x u y : E} {k s l : ℝ}
    (r : Refines α ω x u y k s l) (nz : y ≠ 0) :
    Refines α ω x u (unit y) k s (‖y‖⁻¹ * l) := by
  have pos := inv_pos.mpr (norm_pos_iff.mpr nz)
  constructor
  · intro i
    rw [unit,map_smul,smul_eq_mul,mul_pos_iff_of_pos_left pos,←neg_pos (a := ‖y‖⁻¹ * α i y),←mul_neg,mul_pos_iff_of_pos_left pos,neg_pos]
    exact r.1 i
  intro j
  rw [unit,map_smul,smul_eq_mul,mul_lt_mul_iff_right₀ pos,ne_eq,mul_right_inj' pos.ne']
  exact r.2 j

/-- An improving strict selection, with the normalized direction and
threshold and the specified parabolic. -/
theorem refineStrict (α : I → E →ₗ[ℝ] ℝ) (ω : J → E →ₗ[ℝ] ℝ) (k s : ℝ)
    {x u v : E} {c : ℝ} (hx : ‖x‖ = 1) (e : ⟪x,u⟫ = c)
    (vx : ⟪v,x⟫ = c) (vu : ⟪v,u⟫ = ‖u‖^2) (ne : u ≠ c • x) (hc : 0 < c) :
    ∃ y : E, ∃ l : ℝ, ‖y‖ = 1 ∧ 0 < ⟪v,y⟫ ∧ ⟪v,y⟫ < c ∧ Refines α ω x u y k s l :=
  let ⟨t,h,r⟩ := ((perturb hx e vx vu ne hc).and (simultaneous α ω x u k s)).exists
  ⟨unit (x-t • u),_,norm_unit h.1,h.2.1,h.2.2,normalize r h.1⟩

variable [FiniteDimensional ℝ E]

theorem projected (K : Submodule ℝ E) (v : E) {x : E} (hx : x ∈ K) :
    ⟪x, K.starProjection v⟫ = ⟪x,v⟫ := by
  have h := (K.mem_orthogonal _).mp (Submodule.sub_starProjection_mem_orthogonal v) x hx
  rw [inner_sub_right,sub_eq_zero] at h
  exact h.symm

theorem viaProjection (α : I → E →ₗ[ℝ] ℝ) (ω : J → E →ₗ[ℝ] ℝ) (k s : ℝ)
    (K : Submodule ℝ E) {x v : E} (hx : ‖x‖ = 1) (hK : x ∈ K)
    (hc : 0 < ⟪v,x⟫) (ne : K.starProjection v ≠ ⟪v,x⟫ • x) :
    ∃ y : E, ∃ l : ℝ, ‖y‖ = 1 ∧ 0 < ⟪v,y⟫ ∧ ⟪v,y⟫ < ⟪v,x⟫ ∧
      Refines α ω x (K.starProjection v) y k s l :=
  let u := K.starProjection v
  let mem : u ∈ K := (K.orthogonalProjection v).property
  let p := (projected K v hK).trans (real_inner_comm v x)
  let r := (real_inner_comm u v).trans
    ((projected K v mem).symm.trans (real_inner_self_eq_norm_sq u))
  refineStrict α ω k s hx p rfl r ne hc

/-- The term at size zero is parallel precisely when the residual
part vanishes. For a chain H ≤ K the strict part is automatic if
the two projections are distinct. -/
theorem projection_ne (H K : Submodule ℝ E) (inc : H ≤ K)
    {x v : E} (hx : x ∈ H) (h : H.starProjection v ≠ K.starProjection v) (c : ℝ) :
    K.starProjection v ≠ c • x := by
  intro e
  exact h (Submodule.eq_starProjection_of_mem_orthogonal (e.symm ▸ H.smul_mem c hx)
    (Submodule.orthogonal_le inc (Submodule.sub_starProjection_mem_orthogonal v)))

theorem parallel {K : Submodule ℝ E} {x v : E} {c : ℝ} (h : K.starProjection v = c • x)
    (ω : E →ₗ[ℝ] ℝ) {k : ℝ} (e : ω x = k) : ω (K.starProjection v) = c*k := by
  rw [h,map_smul,smul_eq_mul,e]

end BKN.Directions
#print axioms BKN.Directions.identity
#print axioms BKN.Directions.perturb
#print axioms BKN.Directions.simultaneous
#print axioms BKN.Directions.refineStrict
#print axioms BKN.Directions.viaProjection
#print axioms BKN.Directions.projection_ne
