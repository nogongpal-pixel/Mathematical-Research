module

public import MirrorPeriods.Sunset.CircleLog
public import MirrorPeriods.Sunset.Comparison

/-!
# Log-integrability and absence of atoms

A uniform upper bound and a fiberwise lower bound on the mean control
the integral of the absolute value.
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Sunset

open MeasureTheory Filter
open scoped Topology
open Real


variable {n : ℕ}

private theorem fiber_integrable {f : Phase × Angles n → ℝ} {g : Angles n → ℝ} {C : ℝ}
    (hf : Measurable f) (hg : Integrable g (torus n))
    (hC : 0 ≤ C) (hc : ∀ y, f y ≤ C)
    (hi : ∀ᵐ x ∂torus n, Integrable (fun t => f (t, x)) angular)
    (hl : ∀ᵐ x ∂torus n, g x ≤ ∫ t, f (t, x) ∂angular) :
    Integrable f (angular.prod (torus n)) := by
  refine (integrable_prod_iff' hf.aestronglyMeasurable).mpr ⟨hi, ?_⟩
  refine ((integrable_const (2 * C)).sub hg).mono'
    hf.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable ?_
  filter_upwards [hi, hl] with x hx hxl
  rw [Real.norm_of_nonneg (integral_nonneg fun t => norm_nonneg _), Pi.sub_apply]
  refine (integral_mono (g := fun t => 2 * C - f (t, x)) hx.norm
    ((integrable_const _).sub hx) (fun t => ?_)).trans ?_
  · rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hc (t, x)]
  rw [integral_sub (integrable_const _) hx, integral_const, probReal_univ, one_smul]
  exact sub_le_sub_left hxl _

theorem walk_cons (x : Angles (n+1)) :
    walk x = step (x 0) + walk (omitStep 0 x) :=
  Fin.sum_univ_succAbove (fun j => step (x j)) 0

private theorem walk_comp_ae {p : ℂ → Prop} (hp : MeasurableSet {z | p z})
    (h : ∀ᵐ x ∂torus n, ∀ᵐ t ∂angular, p (step t + walk x)) :
    ∀ᵐ x ∂torus (n+1), p (walk x) := by
  have hm : MeasurableSet {y : Phase × Angles n | p (step y.1 + walk y.2)} :=
    hp.preimage (show Measurable (fun y : Phase × Angles n => step y.1 + walk y.2) by fun_prop)
  have hp' : ∀ᵐ y ∂angular.prod (torus n), p (step y.1 + walk y.2) :=
    (Measure.ae_prod_iff_ae_ae hm).mpr
      ((Measure.ae_ae_comm (p := fun t x => p (step t + walk x)) hm).mpr h)
  simp only [walk_cons]
  exact (measurePreserving_piFinSuccAbove (fun _ => angular)
    (0 : Fin (n+1))).quasiMeasurePreserving.ae hp'

private theorem walk_comp_integrable {f : ℂ → ℝ}
    (h : Integrable (fun y : Phase × Angles n => f (step y.1 + walk y.2))
      (angular.prod (torus n))) :
    Integrable (fun x => f (walk x)) (torus (n+1)) := by
  simp only [walk_cons]
  exact (measurePreserving_piFinSuccAbove (fun _ => angular)
    (0 : Fin (n+1))).integrable_comp_of_integrable h

theorem walk_avoid_zero (hn : 1 ≤ n) : ∀ᵐ x ∂torus n, walk x ≠ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  refine walk_comp_ae (p := fun z => z ≠ 0) (measurableSet_singleton _).compl
    (Eventually.of_forall fun x => ?_)
  exact (step_avoid (-walk x)).mono fun _ ht h => ht (eq_neg_of_add_eq_zero_left h)

theorem height_avoid (hn : 2 ≤ n) (u : ℝ) : ∀ᵐ x ∂torus n, height x ≠ u := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := n) (by omega)
  refine walk_comp_ae (p := fun z => ‖z‖^2 ≠ u)
    (measurableSet_eq_fun (measurable_id.norm.pow_const 2) measurable_const).compl ?_
  exact (walk_avoid_zero (Nat.le_of_succ_le_succ hn)).mono fun _ hx => step_avoid_height hx u

theorem step_walk_bound (t : Phase) (x : Angles n) :
    ‖step t + walk x‖ ≤ 1 + (n : ℝ) := by
  refine (norm_add_le _ _).trans (add_le_add (norm_step t).le ((norm_sum_le _ _).trans ?_))
  simp [norm_step]

theorem walk_log_integrable (hn : 1 ≤ n) :
    Integrable (fun x => log ‖walk x‖) (torus n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  apply walk_comp_integrable (f := fun z => log ‖z‖)
  refine fiber_integrable (by fun_prop) (integrable_const 0)
    (C := 1 + (m : ℝ)) (by positivity) (fun y => ?_)
    (Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
  · exact (log_le_self (norm_nonneg _)).trans (step_walk_bound y.1 y.2)
  · simpa only [sub_neg_eq_add] using log_step_integrable (-walk x)
  · simpa only [sub_neg_eq_add] using log_step_nonneg (-walk x)

theorem height_log_integrable (hn : 2 ≤ n) (u : ℝ) :
    Integrable (fun x => log |height x - u|) (torus n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := n) (by omega)
  apply walk_comp_integrable (f := fun z => log |‖z‖^2 - u|)
  refine fiber_integrable (by fun_prop) (walk_log_integrable (Nat.le_of_succ_le_succ hn))
    (C := (1 + (m : ℝ)) ^ 2 + |u|) (by positivity) (fun y => ?_)
    ((walk_avoid_zero (Nat.le_of_succ_le_succ hn)).mono fun _ hx => step_log_height_integrable hx u)
    ((walk_avoid_zero (Nat.le_of_succ_le_succ hn)).mono fun _ hx => step_log_height_lower hx u)
  refine (log_le_self (abs_nonneg _)).trans ((abs_sub _ _).trans (add_le_add_left ?_ _))
  exact (abs_of_nonneg (sq_nonneg _)).trans_le
    (pow_le_pow_left₀ (norm_nonneg _) (step_walk_bound y.1 y.2) _)

end MirrorPeriods.Sunset
