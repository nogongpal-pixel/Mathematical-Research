import Ratio
import Constants
import LogBounds

/-!
The two questions in Dhar, Kim, Kim and Yee, Section 7.
We use just the respective one-hook limit as a hypothesis.
-/
noncomputable section
open Filter
namespace Hook

def RR_one : Prop :=
  Tendsto (fun n => gapHooks false 1 n / congrHooks 5 {1,4} 1 n) atTop
    (nhds (Real.log ((1+Real.sqrt 5)/2) / (2/5)))

def LG_one : Prop :=
  Tendsto (fun n => gapHooks true 1 n / congrHooks 8 {1,5,6} 1 n) atTop
    (nhds ((Real.log (1+Real.sqrt 2)/2) / (3/8)))

theorem rogers_ramanujan (data : RR_one) (t : ℕ) (ht : 3 ≤ t) :
    ∃ N : ℕ, ∀ n ≥ N, gapHooks false t n < congrHooks 5 {1,4} t n := by
  apply eventually_atTop.1
  refine eventual_bias (by decide) (by simp) (by decide) ?_ t
    (log_five.trans_le (coeff_five t ht))
  norm_num [RR_one] at data ⊢
  exact data

theorem little_gollnitz (data : LG_one) (t : ℕ) (ht : 3 ≤ t) :
    ∃ N : ℕ, ∀ n ≥ N, gapHooks true t n < congrHooks 8 {1,5,6} t n := by
  apply eventually_atTop.1
  refine eventual_bias (by decide) (by simp) (by decide) ?_ t
    (log_eight.trans_le (coeff_eight t ht))
  norm_num [LG_one] at data ⊢
  exact data

end Hook
