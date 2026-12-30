module

public import MirrorPeriods.Moments.Equation

/-!
# Hausdorff inequalities survive arbitrary coefficientwise limits of grid models
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Moments

open PowerSeries PowerSeries.WithPiTopology Filter
open scoped Topology

variable {ι : Type*} {l : Filter ι} {A B : ι → PS} {a b : PS}

variable {q : ι → ℝ} {D : ι → PS}

theorem lim_diff (ha : Tendsto A l (𝓝 a)) (m k : ℕ) :
    Tendsto (fun i => diff (A i) m k) l (𝓝 (diff a m k)) := by
  induction k generalizing m with
  | zero => exact lim_coeff ha m
  | succ k ih => exact (ih m).sub (ih (m+1))

theorem lim_hausdorff [l.NeBot] (ha : Tendsto A l (𝓝 a)) (he : ∀ᶠ i in l, Hausdorff (A i)) :
    Hausdorff a := by
  exact fun m k => ge_of_tendsto (lim_diff ha m k) (he.mono fun _ h => h m k)

theorem lim_trace (hq : Tendsto q l (𝓝 1)) (ha : Tendsto A l (𝓝 a))
    (he : ∀ᶠ i in l, Inside (q i) ∧ Approx (q i) (A i) (B i) (D i)) :
    Tendsto D l (𝓝 (θ a)) := by
  refine (tendsto_iff_coeff_tendsto ℝ _ _ _).mpr fun m => ?_
  have hq' : Tendsto (fun i => (q i)^m) l (𝓝 1) := by simpa using hq.pow m
  have ht := lim_coeff (lim_θ ha) m
  have lo := hq'.mul ht
  have hi := ht.div hq' one_ne_zero
  simp only [one_mul, div_one] at lo hi
  exact lo.squeeze' hi (he.mono fun _ h => (h.2.squeeze m).1)
    (he.mono fun _ h => (le_div_iff₀' (pow_pos h.1.pos m)).mpr (h.2.squeeze m).2)

theorem approximants (he : ∀ᶠ i in l, Inside (q i) ∧ Spectral (q i) (A i)) :
    ∃ B D : ι → PS, ∀ᶠ i in l, Inside (q i) ∧ Approx (q i) (A i) (B i) (D i) := by
  have h : ∀ i, ∃ v : PS × PS, Inside (q i) ∧ Spectral (q i) (A i) →
      Approx (q i) (A i) v.1 v.2 := by
    intro i
    by_cases hi : Inside (q i) ∧ Spectral (q i) (A i)
    · exact (hi.2.approx hi.1).elim fun P hP => hP.elim fun T hT => ⟨(P,T), fun _ => hT⟩
    exact ⟨(0,0), fun h => (hi h).elim⟩
  exact (Classical.skolem.mp h).elim fun v hv =>
    ⟨fun i => (v i).1, fun i => (v i).2, he.mono fun i hi => ⟨hi.1, hv i hi⟩⟩

theorem grid_limit [l.NeBot] (hq : Tendsto q l (𝓝 1)) (ha : Tendsto A l (𝓝 a))
    (he : ∀ᶠ i in l, Inside (q i) ∧ Spectral (q i) (A i)) (h0 : constantCoeff a = 0) :
    Hausdorff (exponential a) := by
  obtain ⟨P, T, ht⟩ := approximants he
  exact lim_hausdorff (lim_solution (solves_exp h0)
    (ht.mono fun _ h => ⟨h.2.norm, h.2.zero, h.2.deriv⟩) (lim_trace hq ha ht))
    (ht.mono fun _ h => h.2.pos)

end MirrorPeriods.Moments
