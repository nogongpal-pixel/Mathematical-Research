import LadderBox.CurrentDerivatives
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section
namespace LadderBox.Ordered
open Matrix Finset
open scoped Matrix ContDiff

variable {n : ℕ} {a b c r h A B : V n} {d τ : ℝ}

def first (p : P n) : P n :=
  (recovered p.1 p.2.1 p.2.2.1 p.2.2.2, p.2)

def second (p : P n) : P n :=
  (p.1, gap p.2.1 / p.1, recoverEdges p.2.2.1 p.1, p.2.2.2 / p.1 (Fin.last n))

def third (p : P n) : P n :=
  (solveA p.1 p.2.1 p.2.2.1 p.2.2.2, p.2)

theorem first_smooth {p : P n} (hp : p ∈ region n) :
    ContDiffAt ℝ ∞ first p := by
  apply ContDiffAt.prodMk _ (by fun_prop)
  apply contDiffAt_pi.mpr
  intro i
  have hn := (potential_pos hp.1.2 hp.2.1.2 hp.2.2.1 hp.2.2.2 i).ne'
  apply ContDiffAt.inv (f := fun q : P n => potential q.1 q.2.1 q.2.2.1 q.2.2.2 i) _ hn
  unfold potential
  fun_prop

theorem prev_smooth (r : V n) (i) : ContDiffAt ℝ ∞ (fun u => prev u i) r := by
  cases i using Fin.cases with
  | zero => simp only [prev_zero]; fun_prop
  | succ j => simp only [prev_succ]; fun_prop

theorem second_smooth {p : P n} (hr : ∀ i, 0 < p.1 i) (hh : ∀ i, 0 < p.2.2.1 i) :
    ContDiffAt ℝ ∞ second p := by
  unfold second
  apply ContDiffAt.prodMk (by fun_prop)
  apply ContDiffAt.prodMk
  · apply contDiffAt_pi.mpr
    intro i
    simp only [Pi.div_apply, gap, mulVec, dotProduct]
    refine ContDiffAt.div ?_ ?_ ?_
    · fun_prop
    · fun_prop
    · exact (hr i).ne'
  apply ContDiffAt.prodMk
  · apply contDiffAt_pi.mpr
    intro i
    unfold recoverEdges
    refine ContDiffAt.inv ?_ ?_
    case refine_2 => exact (mul_pos (mul_pos (hh i) (prev_pos hr i)) (hr i)).ne'
    apply ContDiffAt.mul
    · apply ContDiffAt.mul
      · fun_prop
      · exact (prev_smooth p.1 i).comp p (by fun_prop : ContDiffAt ℝ ∞ (fun q : P n => q.1) p)
    · fun_prop
  · refine ContDiffAt.div ?_ ?_ ?_
    · fun_prop
    · fun_prop
    · exact (hr _).ne'

theorem third_smooth {p : P n} (hr : ∀ i, 0 < p.1 i) :
    ContDiffAt ℝ ∞ third p := by
  unfold third
  apply ContDiffAt.prodMk _ (by fun_prop)
  apply contDiffAt_pi.mpr
  intro i
  simp only [solveA, Q_load, zero_add]
  simp only [Pi.add_apply, Pi.mul_apply, Pi.single_apply, gap, mulVec, dotProduct, Pi.sub_apply]
  refine ContDiffAt.div ?_ ?_ ?_
  · have hprev (k) : ContDiffAt ℝ ∞ (fun q : P n => prev q.1 k) p :=
      (prev_smooth p.1 k).comp p (by fun_prop : ContDiffAt ℝ ∞ (fun q : P n => q.1) p)
    split_ifs <;> fun_prop
  · fun_prop
  · exact (hr i).ne'

theorem compose_decode {p : P n} (hp : p ∈ region n) :
    third (second (first p)) = decode p := by
  have hr := recovered_pos hp.1.2 hp.2.1.2 hp.2.2.1 hp.2.2.2
  have hs := solveA_eq (fun i => (hr i).ne') (recovered_load hp.1.2 hp.2.1.2 hp.2.2.1 hp.2.2.2)
  exact Prod.ext hs rfl

open Filter Topology

theorem region_open (n : ℕ) : IsOpen (region n) := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have hA : ∀ᶠ q : P n in 𝓝 p, ∀ i, 0 < gap q.1 i := by
    apply eventually_all.mpr
    intro i
    have hg : ContinuousAt (fun q : P n => gap q.1 i) p := by
      simp only [gap, mulVec, dotProduct]
      fun_prop
    exact continuousAt_const.eventually_lt hg ((gap_pos_iff _).mpr hp.1 i)
  have hB : ∀ᶠ q : P n in 𝓝 p, ∀ i, 0 < gap q.2.1 i := by
    apply eventually_all.mpr
    intro i
    have hg : ContinuousAt (fun q : P n => gap q.2.1 i) p := by
      simp only [gap, mulVec, dotProduct]
      fun_prop
    exact continuousAt_const.eventually_lt hg ((gap_pos_iff _).mpr hp.2.1 i)
  have hh : ∀ᶠ q : P n in 𝓝 p, ∀ i, 0 < q.2.2.1 i := by
    apply eventually_all.mpr
    intro i
    have hg : ContinuousAt (fun q : P n => q.2.2.1 i) p := by fun_prop
    exact continuousAt_const.eventually_lt hg (hp.2.2.1 i)
  have ht : ∀ᶠ q : P n in 𝓝 p, 0 < q.2.2.2 := by
    have hg : ContinuousAt (fun q : P n => q.2.2.2) p := by fun_prop
    exact continuousAt_const.eventually_lt hg hp.2.2.2
  filter_upwards [hA,hB,hh,ht] with q h1 h2 h3 h4
  exact ⟨(gap_pos_iff _).mp h1, (gap_pos_iff _).mp h2, h3, h4⟩

theorem decode_local {p : P n} (hp : p ∈ region n) :
    decode =ᶠ[𝓝 p] third ∘ second ∘ first := by
  filter_upwards [(region_open n).mem_nhds hp] with q hq
  exact (compose_decode hq).symm

theorem decode_smooth {p : P n} (hp : p ∈ region n) :
    ContDiffAt ℝ ∞ decode p := by
  have hr : ∀ i, 0 < (first p).1 i :=
    recovered_pos hp.1.2 hp.2.1.2 hp.2.2.1 hp.2.2.2
  have h1 := first_smooth hp
  have h2 := second_smooth (p := first p) hr hp.2.2.1
  have h3 := third_smooth (p := second (first p)) hr
  exact (h3.comp p (h2.comp p h1)).congr_of_eventuallyEq (decode_local hp)

end LadderBox.Ordered
