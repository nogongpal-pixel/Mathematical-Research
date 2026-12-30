module

public import MirrorPeriods.Moments.Deform

/-!
# Specializing the q-Pochhammer and harmonic factors at one
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Moments

open Filter PowerSeries PowerSeries.WithPiTopology
open scoped Topology

def poch (a : ℝ) (m : ℕ) := ∏ i ∈ range m, (a+i)/(1+i)
def harm (a : ℝ) (m : ℕ) := ∑ i ∈ range m, (1/(a+i) - 1/(1+(i:ℝ)))
def scaled (q u : ℝ) (i : ℕ) := (1-u*q^i)/(1-q)

variable {u : ℝ → ℝ} {a : ℝ}

theorem scaled_eq {q : ℝ} (hq : Inside q) (v : ℝ) (i : ℕ) :
    scaled q v i = (1-v)/(1-q) * q^i + ∑ j ∈ range i, q^j := by
  rw [scaled, div_eq_iff hq.sub.ne', add_mul, mul_right_comm _ (q^i),
    div_mul_cancel₀ _ hq.sub.ne', mul_comm _ (1-q), mul_neg_geom_sum]
  ring

theorem Direction.slope (hu : Direction u a) (i : ℕ) :
    Tendsto (fun q => scaled q (u q) i) fromBelow (𝓝 (a+i)) := by
  have hs : Tendsto (fun q => ∑ j ∈ range i, q^j) fromBelow (𝓝 (i:ℝ)) := by
    simpa only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] using
      tendsto_finsetSum (range i) (fun j _ => grid_tendsto.pow j)
  have hl := ((show Tendsto _ _ _ from hu).mul (grid_tendsto.pow i)).add hs
  rw [one_pow, mul_one] at hl
  exact hl.congr' (grid_near.mono fun q hq => (scaled_eq hq (u q) i).symm)

theorem Direction.factor_lim (hu : Direction u a) (i : ℕ) :
    Tendsto (fun q => factor q (u q) i) fromBelow (𝓝 ((a+i)/(1+i))) := by
  exact ((hu.slope i).div (dir_self.slope i) (by positivity)).congr'
    (grid_near.mono fun q hq => div_div_div_cancel_right₀ hq.sub.ne' _ _)

theorem Direction.change_lim (hu : Direction u a) (ha : 0 < a) (i : ℕ) :
    Tendsto (fun q => (1-q)*change q (u q) i) fromBelow
      (𝓝 (1/(a+i) - 1/(1+(i:ℝ)))) := by
  have hx := (tendsto_const_nhds (x := (1:ℝ))).div (hu.slope i) (by positivity)
  have hy := (tendsto_const_nhds (x := (1:ℝ))).div (dir_self.slope i) (by positivity)
  exact (hx.sub hy).congr fun q => by
    simp only [Pi.div_apply, change, increment, scaled, div_div_eq_mul_div,
      one_mul, mul_sub, ← mul_div_assoc, mul_one]

theorem Direction.poch_lim (hu : Direction u a) (m : ℕ) :
    Tendsto (fun q => qPoch q (u q) m) fromBelow (𝓝 (poch a m)) :=
  tendsto_finsetProd _ fun i _ => hu.factor_lim i

theorem Direction.harm_lim (hu : Direction u a) (ha : 0 < a) (m : ℕ) :
    Tendsto (fun q => (1-q)*qHarm q (u q) m) fromBelow (𝓝 (harm a m)) := by
  simp only [qHarm, mul_sum]
  exact tendsto_finsetSum _ fun i _ => hu.change_lim ha i

end MirrorPeriods.Moments
