import K3.StripBase
import K3.StripArea
import K3.Strip
import K3.Hall

/-! Two different targets on one face cannot have a common minimizer.
A fixed-width portion of the segment yields a strip with area linear
in its thickness. The candidate minimizers have strictly smaller mass. -/
open Posture Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace K3
open FacetArea K3.Localization

theorem same_face_unique {x a b : Boundary} {i : Fin 4}
    (hxa : (x,a) ∈ contact) (hxb : (x,b) ∈ contact)
    (hi : a i = 0) (hj : b i = 0) : a = b := by
  by_contra hne
  let σ := Equiv.swap (0:Fin 4) i
  have ha : a (σ 0) = 0 := by simpa [σ] using hi
  have hb : b (σ 0) = 0 := by simpa [σ] using hj
  obtain ⟨c,hc,hd⟩ := StripArea.exists_third σ ha hb hne
  obtain ⟨C,hC,hupper⟩ := StripArea.upper σ ha hb hc hd
  obtain ⟨q,hq⟩ := Strip.concentrate c hxa hxb
  let D := |det (coords σ b) (coords σ a) (coords σ c)|
  have hD : 0 < D := abs_pos.mpr hd
  let δ := D / (3200*C)
  have hδ : 0 < δ := by unfold δ; positivity
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hsm : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ≤ 1/4 :=
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4))
  obtain ⟨ε,hp,he,h⟩ := (hpos.and (hsm.and (hq δ hδ))).exists
  change 0 < ε at hp
  let p := Strip.diff a b x
  have hm : μ.real (StripBase.region b a c ε) ≤ C * (100 * ε) * δ := by
    refine le_trans ?_ (hupper p q _ _ (mul_pos (by norm_num) hp) hδ)
    apply Hall.mass_measurable (StripBase.compact b a c ε).measurableSet
    intro y hy u hu
    obtain ⟨s,t,hs,ht,hy'⟩ := StripBase.shape he hy
    apply h (1-s) t ⟨by linarith only [hs.2],by linarith only [hs.1]⟩ ht y _ u hu
    intro j
    rw [hy' j]
    ring
  rw [StripBase.area σ ha hb hc hp he] at hm
  have hl : C * (100 * ε) * δ = D * ε / 32 := by
    unfold δ
    field_simp
    ring
  rw [hl] at hm
  change D * ε / 16 ≤ D * ε / 32 at hm
  linarith only [hm,mul_pos hD hp]

end K3
