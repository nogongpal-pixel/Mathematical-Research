/-
Model ID: GPT-6 (exact ID unavailable)
The evaluated Haar series cannot have a Laurent polynomial normalization
for either of the two inverse torus factors in CentralTwist.md.
-/
import LaurentBound
import FiniteShell

noncomputable section
namespace BKN.Five
open Filter Topology

abbrev Expo := ℤ × ℤ × ℤ

def laurent (s : Finset Expo) (p : Expo → ℂ) (u v w : ℂ) : ℂ :=
  ∑ i ∈ s, p i * u^i.1 * v^i.2.1 * w^i.2.2

/-- A Laurent identity on a punctured neighborhood in the degree variable.
    The radius can depend on each pair of nonzero torus parameters. -/
def IsLaurent (a : ℂ) (P : ℂ → ℂ → ℂ → ℂ) : Prop :=
  ∃ (s : Finset Expo) (p : Expo → ℂ),
    ∀ v w : ℂ, v ≠ 0 → w ≠ 0 → ∀ᶠ u : ℂ in 𝓝[≠] 0,
      ∃ z : ℂ, HasSum (fun d => shell a v w d * u^d) z ∧
        z * P u v w = laurent s p u v w

lemma allZero (f : Grid) (h : ∀ v w : ℂ, v ≠ 0 → w ≠ 0 → GridSum f v w 0) :
    ∀ k l, f k l = 0 :=
  let hn : ∀ᶠ z : ℂ in 𝓝[≠] 0, z ≠ 0 := eventually_mem_nhdsWithin
  let vanish (w : ℂ) (hw : w ≠ 0) : ∀ k, val (f k) w = 0 :=
    uniqueZero (fun k => val (f k) w) (hn.mono fun v hv =>
      let ⟨r,hr,hs⟩ := h v w hv hw
      (show (fun k => val (f k) w) = r from funext fun k => (hr k).value).symm ▸ hs)
  fun k => uniqueZero (f k) (hn.mono fun w hw =>
    let ⟨_,hr,_⟩ := h 1 w one_ne_zero hw
    let he := (hr k).value.symm.trans (vanish w hw k)
    he ▸ hr k)

lemma vanishing (f : Series ℂ) (s : Finset Expo) (p : Expo → ℂ)
    (h : ∀ v w : ℂ, v ≠ 0 → w ≠ 0 → ∀ᶠ u : ℂ in 𝓝[≠] 0,
      Expansion f u v w (laurent s p u v w)) :
    ∃ D : ℕ, ∀ d, D ≤ d → ∀ k l, f d k l = 0 :=
  let B := s.sup (fun i => i.1.toNat)
  ⟨B+1, fun d hd => allZero (f d) fun v w hv hw =>
    let ev := h v w hv hw
    let hi (i : Expo) (his : i ∈ s) : i.1 < (d:ℤ) :=
      let hu : i.1.toNat ≤ B := Finset.le_sup (f := fun j => j.1.toNat) his
      by omega
    let hz := laurentBound (fun n => evalGrid (f n) v w) s p v w
      (ev.mono fun _ he => he.canonical) d hi
    let ⟨_,r,hr,_⟩ := ev.exists
    let he := (hr d).value.symm.trans hz
    he ▸ hr d⟩

theorem noLaurent (a : ℂ) (ha : a ≠ 0) :
    ¬ (IsLaurent a polynomial ∨ IsLaurent a (fun _ _ _ => 1)) :=
  fun h => (data a ha).obstruction (coeff a) ⟨coeff₁ a ha, coeff₂ a ha⟩
    (h.imp
      (fun ⟨s,p,H⟩ => vanishing ((data a ha).euler (coeff a)) s p fun v w hv hw =>
        (H v w hv hw).mono fun _ ⟨_,hs,he⟩ => he ▸ (expand hs).euler ha)
      (fun ⟨s,p,H⟩ => vanishing (coeff a) s p fun v w hv hw =>
        (H v w hv hw).mono fun _ ⟨z,hs,he⟩ =>
          let eq := (mul_one z).symm.trans he
          eq ▸ expand hs))

end BKN.Five
#print axioms BKN.Five.noLaurent
