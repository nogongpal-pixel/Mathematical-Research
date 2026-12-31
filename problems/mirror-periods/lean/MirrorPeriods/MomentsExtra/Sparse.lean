module

public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# A Rolle argument for the zero count of sparse polynomials
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Moments

open Finset Filter
open scoped Topology


variable {n : ℕ}

def sparse (e : Fin n → ℕ) (c : Fin n → ℝ) (t : ℝ) := ∑ i, t^(e i) * c i

def gaps (e : Fin (n+1) → ℕ) (i : Fin n) := e i.succ - e 0

def reduced (e : Fin (n+1) → ℕ) (c : Fin (n+1) → ℝ) (t : ℝ) :=
  c 0 + sparse (gaps e) (c ∘ Fin.succ) t

variable {e : Fin (n+1) → ℕ}

theorem gaps_pos (he : StrictMono e) (i : Fin n) : 0 < gaps e i :=
  Nat.sub_pos_of_lt (he (Fin.succ_pos i))

theorem gaps_mono (he : StrictMono e) :
    StrictMono (fun i => gaps e i - 1) := by
  intro i j h
  have hi := he (Fin.succ_pos i)
  have hj := he (Fin.strictMono_succ h)
  simp only [gaps]
  omega

theorem sparse_factor (he : StrictMono e) (c : Fin (n+1) → ℝ) (t : ℝ) :
    sparse e c t = t^(e 0) * reduced e c t := by
  rw [reduced, sparse, sparse, Fin.sum_univ_succ, mul_add, Finset.mul_sum]
  congr 1
  refine sum_congr rfl (fun i _ => ?_)
  rw [← mul_assoc, ← pow_add, gaps, Nat.add_sub_of_le (he (Fin.succ_pos i)).le,
    Function.comp_apply]

theorem reduced_deriv (e : Fin (n+1) → ℕ) (c : Fin (n+1) → ℝ) (t : ℝ) :
    HasDerivAt (reduced e c)
      (sparse (fun i => gaps e i - 1) (fun i => gaps e i * c i.succ) t) t := by
  refine HasDerivAt.const_add (c 0) ?_
  unfold sparse
  refine HasDerivAt.fun_sum ?_
  intro i _
  convert! (hasDerivAt_pow (gaps e i) t).mul_const (c i.succ) using 1
  rw [mul_left_comm, mul_assoc]

theorem interlacing {x : Fin (n+1) → ℝ} {f g : ℝ → ℝ}
    (hx : StrictMono x) (hp : ∀ i, 0 < x i) (hf : ∀ i, f (x i) = 0)
    (hd : ∀ t, HasDerivAt f (g t) t) :
    ∃ y : Fin n → ℝ, StrictMono y ∧ (∀ i, 0 < y i) ∧ (∀ i, g (y i) = 0) := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)
  have hv (i : Fin n) : ∃ t ∈ Set.Ioo (x i.castSucc) (x i.succ), g t = 0 :=
    exists_hasDerivAt_eq_zero (hx Fin.castSucc_lt_succ) hc.continuousOn
      ((hf _).trans (hf _).symm) (fun t _ => hd t)
  choose y hy h0 using hv
  refine ⟨y, ?_, fun i => (hp _).trans (hy i).1, h0⟩
  intro i j hij
  exact (hy i).2.trans_le ((hx.monotone (Fin.succ_le_castSucc_iff.mpr hij)).trans (hy j).1.le)

/-- A combination of n distinct monomials vanishing at n ordered positive
points has all coefficients zero. -/
theorem sparse_zero {d : Fin n → ℕ} {c x : Fin n → ℝ} (he : StrictMono d)
    (hx : StrictMono x) (hp : ∀ i, 0 < x i) (h : ∀ i, sparse d c (x i) = 0) : c = 0 := by
  induction n with
  | zero => exact funext (fun i => Fin.elim0 i)
  | succ n ih =>
  have hr (i : Fin (n+1)) : reduced d c (x i) = 0 := by
    have hi := h i
    rw [sparse_factor he] at hi
    exact (mul_eq_zero.mp hi).resolve_left (pow_ne_zero _ (hp i).ne')
  obtain ⟨y, hy, hypos, hy0⟩ := interlacing hx hp hr (reduced_deriv d c)
  have ht := ih (gaps_mono he) hy hypos hy0
  have hs (i : Fin n) : c i.succ = 0 := by
    have hi : (gaps d i:ℝ) * c i.succ = 0 := congrFun ht i
    exact (mul_eq_zero.mp hi).resolve_left (Nat.cast_ne_zero.mpr (gaps_pos he i).ne')
  have h0 : c 0 = 0 := by simpa [reduced, sparse, hs] using hr 0
  funext i
  exact Fin.cases (motive := fun j => c j = 0) h0 hs i

end MirrorPeriods.Moments
