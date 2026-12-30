import K3.Reciprocal

/-! The contacts of a thin strip along the middle of a segment concentrate
at a single pair of projected slope coordinates. No uniqueness or strict
convexity of contacts is assumed. -/

open Posture Set Filter Topology
noncomputable section
namespace K3.Strip
open Convergence K3.Localization Reciprocal

/-- Slope measured along the segment from b to a. -/
def diff (a b u : Boundary) : ℝ := pairing a u - pairing b u

theorem continuous_diff (a b : Boundary) : Continuous (diff a b) :=
  (continuous_pairing a).sub (continuous_pairing b)

/-- Both nonnegative endpoint errors are small. The transverse coordinate
is bounded above by the transverse coordinate of every common minimizer. -/
theorem weighted_bound {A B Q q s t ε : ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hQ : |Q| ≤ 4) (hq : |q| ≤ 4)
    (hs : s ∈ Icc (1/4 : ℝ) (3/4)) (ht : t ∈ Icc (ε/2) ε)
    (hp : 0 < ε) (he : ε ≤ 1/2)
    (h : (1-t)*((1-s)*A + s*B) + t*(B + Q - q) ≤ 0) :
    A+B ≤ 64*ε ∧ Q ≤ q := by
  have htpos := (half_pos hp).trans_le ht.1
  have h₁ : (A+B)/4 ≤ (1-s)*A+s*B := by
    linarith only [mul_le_mul_of_nonneg_right hs.1 hb,
      mul_le_mul_of_nonneg_right hs.2 ha]
  have h₂ : (A+B)/8 ≤ (1-t)*((1-s)*A+s*B) := by
    have h₃ : 1/2 ≤ 1-t := by linarith only [ht.2, he]
    have h₄ : 0 ≤ (A+B)/4 := by positivity
    linarith only [mul_le_mul h₃ h₁ h₄ ((by norm_num : (0:ℝ) ≤ 1/2).trans h₃)]
  have h₅ : (A+B)/8 ≤ t*(q-Q) := by
    linarith only [h,h₂,mul_nonneg htpos.le hb]
  constructor
  · have hd : q-Q ≤ 8 := by linarith only [(abs_le.mp hq).2,(abs_le.mp hQ).1]
    linarith only [h₅, mul_le_mul_of_nonneg_left hd htpos.le,ht.2]
  by_contra! hn
  exact (mul_neg_of_pos_of_neg htpos (sub_neg.mpr hn)).not_ge
    ((by positivity : 0 ≤ (A+B)/8).trans h₅)

/-- Compactness gives a uniform lower bound on the transverse coordinate
whenever the two nonnegative endpoint errors have small sum. -/
theorem lower_near_zero {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {F Q : X → ℝ} (hf : Continuous F) (hq : Continuous Q) (hF : ∀ u, 0 ≤ F u)
    {q : ℝ} (hm : ∀ u, F u = 0 → q ≤ Q u) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ u, F u ≤ 64*ε → q-δ ≤ Q u := by
  by_cases hbad : {u | Q u ≤ q-δ}.Nonempty
  · obtain ⟨v,hv,hmin⟩ := (isClosed_le hq continuous_const).isCompact.exists_isMinOn
      hbad hf.continuousOn
    have hp : 0 < F v := (hF v).lt_of_ne (by
      intro he
      exact (sub_lt_self q hd).not_ge ((hm v he.symm).trans hv))
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by positivity : (0:ℝ) < F v / 64))]
      with ε _ hε
    intro u hu
    by_contra! hn
    change ε < F v / 64 at hε
    have hle : F v ≤ F u := hmin (show u ∈ {u | Q u ≤ q-δ} from hn.le)
    linarith only [hu,hle,hε]
  exact Eventually.of_forall fun _ u _ => le_of_not_gt fun hn => hbad ⟨u,hn.le⟩

/-- General version in cost coordinates. A and B measure excess over the
minimum costs at the two endpoints. Q is the difference in the linear costs
between a third point and the second endpoint. -/
theorem collapse {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {A B Q : X → ℝ} (ha : Continuous A) (hb : Continuous B) (hq : Continuous Q)
    (hA : ∀ u, 0 ≤ A u) (hB : ∀ u, 0 ≤ B u) (hQ : ∀ u, |Q u| ≤ 4)
    {x : X} (hxa : A x = 0) (hxb : B x = 0) :
    ∃ q : ℝ, ∀ δ : ℝ, 0 < δ → ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ s t : ℝ,
    s ∈ Icc (1/4 : ℝ) (3/4) → t ∈ Icc (ε/2) ε → ∀ u : X,
    (∀ v, A v = 0 → B v = 0 →
      (1-t)*((1-s)*A u + s*B u) + t*(B u + Q u - Q v) ≤ 0) →
    |A u-B u| ≤ 100*ε ∧ |Q u-q| ≤ δ := by
  let F := fun u => A u + B u
  have hF : Continuous F := ha.add hb
  have hn (u) : 0 ≤ F u := add_nonneg (hA u) (hB u)
  have hne : {u | F u = 0}.Nonempty := ⟨x, by simp [F,hxa,hxb]⟩
  obtain ⟨v,hv,hmin⟩ := (isClosed_eq hF continuous_const).isCompact.exists_isMinOn
    hne hq.continuousOn
  change A v + B v = 0 at hv
  have ha₀ : A v = 0 := by linarith only [hv,hA v,hB v]
  have hb₀ : B v = 0 := by linarith only [hv,ha₀]
  refine ⟨Q v, fun δ hd => ?_⟩
  have hi (u) (hu : F u = 0) : Q v ≤ Q u := hmin hu
  filter_upwards [lower_near_zero hF hq hn hi hd, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with ε hε hp he
  change 0 < ε at hp
  change ε < 1/2 at he
  intro s t hs ht u hu
  obtain ⟨hub,huq⟩ := weighted_bound (hA u) (hB u) (hQ u) (hQ v) hs ht hp he.le
    (hu v ha₀ hb₀)
  constructor
  · exact abs_le.mpr ⟨by linarith only [hA u,hub,hp], by linarith only [hB u,hub,hp]⟩
  exact abs_le.mpr ⟨by linarith only [hε u hub], by linarith only [huq,hd]⟩

/-- The linear cost on the strip is the affine combination of endpoint
costs and the cost at the transverse vertex. -/
theorem affine_cost {a b c y : Boundary} {s t : ℝ}
    (hy : ∀ i, y i = (1-t)*((1-s)*a i + s*b i) + t*c i) (u : Boundary) :
    pairing u y = (1-t)*((1-s)*pairing u a + s*pairing u b) + t*pairing u c := by
  simp only [pairing, hy, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

def excess (a u : Boundary) : ℝ := objective u a - dual a

theorem continuous_excess (a : Boundary) : Continuous (excess a) :=
  (objective_cont_left a).sub continuous_const

theorem excess_nonneg (a u : Boundary) : 0 ≤ excess a u :=
  sub_nonneg.mpr (dual_le u a)

theorem excess_eq {a u : Boundary} : excess a u = 0 ↔ (u,a) ∈ contact :=
  sub_eq_zero.trans (contact_iff u a).symm

theorem diff_bound (a b u : Boundary) : |diff a b u| ≤ 4 := by
  unfold diff
  exact (abs_sub _ _).trans ((add_le_add (pairing_abs a u) (pairing_abs b u)).trans
    (by norm_num))

theorem diff_excess {a b x : Boundary} (hxa : (x,a) ∈ contact)
    (hxb : (x,b) ∈ contact) (u : Boundary) :
    diff a b u - diff a b x = excess a u - excess b u := by
  rw [diff, diff, excess, excess, ← (contact_iff _ _).mp hxa, ← (contact_iff _ _).mp hxb]
  simp only [objective, pairing_comm a u, pairing_comm b u, pairing_comm a x,
    pairing_comm b x]
  ring

theorem winner_ineq {a b c y : Boundary} {s t : ℝ}
    (hy : ∀ i, y i = (1-t)*((1-s)*a i+s*b i)+t*c i)
    {u : Boundary} (hu : (u,y) ∈ contact) {v : Boundary}
    (hva : (v,a) ∈ contact) (hvb : (v,b) ∈ contact) :
    (1-t)*((1-s)*excess a u + s*excess b u) +
      t*(excess b u + diff c b u - diff c b v) ≤ 0 := by
  have h : objective u y ≤ objective v y := hu v
  rw [objective, objective, affine_cost hy, affine_cost hy] at h
  rw [excess, excess, ← (contact_iff _ _).mp hva, ← (contact_iff _ _).mp hvb]
  simp only [objective, diff, pairing_comm c u, pairing_comm b u, pairing_comm c v,
    pairing_comm b v]
  linarith only [h]

/-- The image of a strip of thickness ε lies in a rectangle with one
side bounded by 200ε and the other tending to zero. -/
theorem concentrate {a b : Boundary} (c : Boundary) {x : Boundary}
    (hxa : (x,a) ∈ contact) (hxb : (x,b) ∈ contact) :
    ∃ q : ℝ, ∀ δ : ℝ, 0 < δ → ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ s t : ℝ,
    s ∈ Icc (1/4 : ℝ) (3/4) → t ∈ Icc (ε/2) ε → ∀ y : Boundary,
    (∀ i, y i = (1-t)*((1-s)*a i + s*b i) + t*c i) → ∀ u : Boundary,
    (u,y) ∈ contact → |diff a b u - diff a b x| ≤ 100*ε ∧ |diff c b u - q| ≤ δ := by
  obtain ⟨q,hq⟩ := collapse (continuous_excess a) (continuous_excess b)
    (continuous_diff c b) (excess_nonneg a) (excess_nonneg b) (diff_bound c b)
    (excess_eq.mpr hxa) (excess_eq.mpr hxb)
  refine ⟨q, fun δ hd => ?_⟩
  filter_upwards [hq δ hd] with ε hε
  intro s t hs ht y hy u hu
  rw [diff_excess hxa hxb]
  exact hε s t hs ht u (fun _ ha hb => winner_ineq hy hu (excess_eq.mp ha) (excess_eq.mp hb))

end K3.Strip
