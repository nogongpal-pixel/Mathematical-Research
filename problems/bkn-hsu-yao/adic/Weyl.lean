/- Model ID: GPT-6 (exact ID unavailable) -/
import WeightCone
import Mathlib.LinearAlgebra.RootSystem.WeylGroup

/-! The five highest weights generate the integral dual monoid up to the Weyl group. -/

noncomputable section
namespace BKN.Five.Split
open RootPairing
open scoped NNReal
set_option maxHeartbeats 800000

abbrev W := groupDatum.weylGroup
def orbit : Set Expo := {a | ∃ (g : W) (i : Fin 5), g • highestWeight i = a}

theorem reflect (b s : Bool) (a : Expo) :
    groupDatum.reflection (b,s) a =
    if b then (a.1,a.2.1,-a.2.2) else (a.1,-a.2.1,a.2.2) := by
  change a - dot a (axis 1 (b,s)) • axis 2 (b,s) = _
  cases b <;> cases s <;> simp [Prod.ext_iff, eval_dot, axis] <;> omega

theorem integral_bounds (a : Expo) :
    a ∈ dualLattice ↔ |a.2.1| ≤ a.1 ∧ 2 * |a.2.2| ≤ a.1 := by
  change realify a ∈ polar cone ↔ _
  rw [realify, polar_bounds]
  norm_cast

theorem invariant (g : W) (a : Expo) : g • a ∈ dualLattice ↔ a ∈ dualLattice := by
  change g.val • a ∈ dualLattice ↔ _
  obtain ⟨g,hg⟩ := g
  revert a
  induction hg using weylGroup.induction
  · rename_i i
    rcases i with ⟨_|_,s⟩ <;> simp [reflect, integral_bounds]
  · simp
  · rename_i x y hx hy ih jh
    intro a
    rw [mul_smul, ih, jh]

private theorem signs {k l m u v : ℤ}
    (h₁ : u = l ∨ u = -l) (h₂ : v = m ∨ v = -m) :
    ∃ g : W, g • (k,l,m) = (k,u,v) := by
  let a := weylGroup.ofIdx groupDatum (false,false)
  let b := weylGroup.ofIdx groupDatum (true,false)
  rcases h₁ with rfl|rfl <;> rcases h₂ with rfl|rfl
  · exact ⟨1, one_smul _ _⟩
  · exact ⟨b, reflect _ _ _⟩
  · exact ⟨a, reflect _ _ _⟩
  · refine ⟨a * b, ?_⟩
    simp [mul_smul, a, b, reflect]

private theorem total_sum (w : List (Fin 5)) :
    (w.map highestWeight).sum =
      (((Highest.total w).1:ℤ), ((Highest.total w).2.1:ℤ), ((Highest.total w).2.2:ℤ)) := by
  induction w
  · rfl
  · rename_i i w ih
    rw [List.map_cons, List.sum_cons, ih]
    simp [highestWeight, Highest.total]

/-- In fact a *single* Weyl element works for all the summands. -/
theorem dominant_sum {x : Expo} (hx : x ∈ dualLattice) :
    ∃ (g : W) (w : List (Fin 5)), g • (w.map highestWeight).sum = x := by
  obtain ⟨k,l,m⟩ := x
  obtain ⟨w,rfl,h₁,h₂⟩ := (Highest.signed_word k l m).mp ((dual_eq _ _ _).mp hx)
  obtain ⟨g,hg⟩ := signs (k:=((Highest.total w).1:ℤ)) h₁ h₂
  exact ⟨g,w,(congrArg (g • ·) (total_sum w)).trans hg⟩

theorem orbit_generates :
    (AddSubmonoid.closure orbit : Set Expo) = dualLattice := by
  refine Set.ext fun x => ⟨fun hx => ?_,fun hx => ?_⟩
  · change x ∈ AddSubmonoid.closure orbit at hx
    induction hx using AddSubmonoid.closure_induction
    · rename_i x h
      obtain ⟨g,i,rfl⟩ := h
      exact (invariant _ _).mpr (generators_ok i).2
    · simp [integral_bounds]
    · rename_i x y _ _ h₁ h₂
      simp only [integral_bounds, Prod.fst_add, Prod.snd_add] at h₁ h₂ ⊢
      exact ⟨(abs_add_le _ _).trans (add_le_add h₁.1 h₂.1), by linarith [abs_add_le x.2.2 y.2.2]⟩
  · obtain ⟨g,w,rfl⟩ := dominant_sum hx
    rw [List.smul_sum]
    apply AddSubmonoid.list_sum_mem
    intro y hy
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact AddSubmonoid.subset_closure ⟨g,i,rfl⟩

def hull : Submodule ℝ≥0 V := Submodule.span ℝ≥0 (realify '' orbit)

private theorem edge4 {s t : ℤ} (hs : s = 2 ∨ s = -2) (ht : t = 1 ∨ t = -1) :
    realify (2,s,t) ∈ hull := by
  obtain ⟨g,hg⟩ := signs (k:=2) hs ht
  exact Submodule.subset_span ⟨_,⟨g,4,hg⟩,rfl⟩

private theorem corners {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (2 * (a+b+c+d), 2 * (a+b-c-d), a-b+c-d) ∈ hull := by
  have H := hull.add_mem
    (hull.add_mem
      (hull.smul_mem (⟨a,ha⟩:ℝ≥0) (edge4 (.inl rfl) (.inl rfl)))
      (hull.smul_mem (⟨b,hb⟩:ℝ≥0) (edge4 (.inl rfl) (.inr rfl))))
    (hull.add_mem
      (hull.smul_mem (⟨c,hc⟩:ℝ≥0) (edge4 (.inr rfl) (.inl rfl)))
      (hull.smul_mem (⟨d,hd⟩:ℝ≥0) (edge4 (.inr rfl) (.inr rfl))))
  norm_num [realify, NNReal.smul_def] at H
  convert H using 1
  simp only [Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

private theorem polar_hull {k l m : ℝ} (h : (k,l,m) ∈ polar cone) :
    (k,l,m) ∈ hull := by
  obtain ⟨hl,hm⟩ := (polar_bounds k l m).mp h
  obtain ⟨h₁,h₂⟩ := abs_le.mp hl
  have h₃ := neg_le_abs m
  have h₄ := le_abs_self m
  let a := min ((k+l)/4) ((k+2*m)/4)
  let b := (k+l)/4 - a
  let c := (k+2*m)/4 - a
  let d := k/2 - a - b - c
  have ha : 0 ≤ a := le_min (by linarith) (by linarith)
  have hb : 0 ≤ b := sub_nonneg.mpr (min_le_left _ _)
  have hc : 0 ≤ c := sub_nonneg.mpr (min_le_right _ _)
  have hd : 0 ≤ d := by
    dsimp only [d,b,c,a]
    rcases min_choice ((k+l)/4) ((k+2*m)/4) with he|he <;> linarith
  convert corners ha hb hc hd using 1
  simp only [Prod.mk.injEq, d,b,c]
  exact ⟨by ring, by ring, by ring⟩

private theorem symmetric (x y : V) : pair x y = pair y x := by
  simp only [pair, mul_comm]

/-- The same orbit generates the whole real dual cone. -/
theorem real_generates : (hull : Set V) = polar cone := by
  refine Set.ext fun x => ⟨fun hx y hy => ?_, polar_hull⟩
  rw [symmetric]
  have he : y ∈ polar hull := by
    rw [hull, polar_span]
    rintro _ ⟨_,⟨g,i,rfl⟩,rfl⟩
    rw [symmetric]
    exact (show realify (g • highestWeight i) ∈ polar cone from (invariant _ _).mpr (generators_ok i).2) y hy
  exact he x hx

open Matrix in
theorem data_701 :
    (∀ i, Dominant (highestWeight i) ∧ highestWeight i ∈ dualLattice) ∧
    (AddSubmonoid.closure orbit : Set Expo) = dualLattice ∧
    (Submodule.span ℝ≥0 (realify '' orbit) : Set V) = polar cone ∧
    ∀ (K : Type) [Field K] [CharZero K] (i : Fin 5),
      Highest.Realizes K (Highest.shape i) ∧
      ∀ q : T K, Highest.omega (torus q) i *ᵥ Highest.vector (Highest.shape i) =
        (character (highestWeight i) q : K) • Highest.vector (Highest.shape i) :=
  ⟨generators_ok, orbit_generates, real_generates, fun _ _ _ i => generator_character i⟩

end BKN.Five.Split
#print axioms BKN.Five.Split.invariant
#print axioms BKN.Five.Split.dominant_sum
#print axioms BKN.Five.Split.orbit_generates
#print axioms BKN.Five.Split.real_generates
#print axioms BKN.Five.Split.data_701
