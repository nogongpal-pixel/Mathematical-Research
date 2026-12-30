module

public import MirrorPeriods.Moments.PairRatios
public import MirrorPeriods.Moments.Law

/-!
# A complementary pair and any number of further q-beta parameters
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Moments

def prodAt (f : ℝ → ℕ → ℝ) (s : List ℝ) (m : ℕ) :=
  (s.map fun x => f x m).prod

def sumAt (f : ℝ → ℕ → ℝ) (s : List ℝ) (m : ℕ) :=
  (s.map fun x => f x m).sum

@[simp] theorem prodAt_cons (f : ℝ → ℕ → ℝ) (x : ℝ) (s : List ℝ) :
    prodAt f (x :: s) = fun m => f x m * prodAt f s m := rfl
@[simp] theorem sumAt_cons (f : ℝ → ℕ → ℝ) (x : ℝ) (s : List ℝ) :
    sumAt f (x :: s) = fun m => f x m + sumAt f s m := rfl

variable {q u v : ℝ} {s : List ℝ}

theorem Partners.law (h : Partners q u v) :
    Law q (pair q u v) (prodAt (qPoch q) [u,v]) (sumAt (qHarm q) [u,v]) := by
  rw [pair, conv_comm]
  simpa only [prodAt_cons, sumAt_cons, show prodAt (qPoch q) [] = fun _ => 1 from rfl,
    show sumAt (qHarm q) [] = fun _ => 0 from rfl, mul_one, add_zero] using
    h.first.law.conv h.second.law

theorem Partners.many (h : Partners q u v)
    (hs : ∀ c ∈ s, Param q c ∧ c ≤ u) :
    ∃ p, Rising u p ∧ Law q p (prodAt (qPoch q) (s ++ [u,v]))
        (sumAt (qHarm q) (s ++ [u,v])) := by
  induction s with
  | nil => exact ⟨_, h.rising, h.law⟩
  | cons c s ih =>
    obtain ⟨p, hr, hp⟩ := ih (fun x hx => hs x (List.mem_cons_of_mem _ hx))
    obtain ⟨hc, hcu⟩ := hs c (List.mem_cons_self)
    exact ⟨_, hr.convolution h.first.param.pos hc.positive (hc.decreases h.first.param hcu),
      hc.law.conv hp⟩

end MirrorPeriods.Moments
