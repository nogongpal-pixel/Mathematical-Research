import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pointwise estimate for the cones over comparison interfaces.
The trial set may contain virtual sites on a comparison edge, at breakpoints
of the true convex envelope. It need not be finite. Only the collection of
cones seen by the point under consideration has to be finite. -/

open Finset
namespace K3.Cone

variable {α β ι : Type*}

/-- A minimizing label at time t when the cost has intercept q and slope d. -/
def Wins (q d : α → ℝ) (t : ℝ) (i : α) : Prop :=
  ∀ j, q i + t * d i ≤ q j + t * d j

/-- Slopes on the lower envelope decrease with time, including all
choices of minimizer at either of two distinct times. -/
theorem Wins.mono {q d : α → ℝ} {s t : ℝ} {a b : α}
    (ha : Wins q d s a) (hb : Wins q d t b) (hst : s < t) : d b ≤ d a := by
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr hst)).mp
  linarith only [ha b, hb a]

private theorem charge_from {q d : α → ℝ} {start stop : α} {u : ℝ}
    (s : Finset ι) (A B : ι → α) (t : ι → ℝ)
    (hu : u < 1) (h₀ : Wins q d u start) (h₁ : Wins q d 1 stop)
    (inside : ∀ e ∈ s, u < t e ∧ t e < 1)
    (inj : Set.InjOn t ↑s)
    (active : ∀ e ∈ s, Wins q d (t e) (A e) ∧ Wins q d (t e) (B e)) :
    ∑ e ∈ s, |d (A e) - d (B e)| ≤ d start - d stop := by
  classical
  induction s using Finset.strongInductionOn generalizing start u with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with hs | hs
    · rw [hs, Finset.sum_empty]
      exact sub_nonneg.mpr (h₀.mono h₁ hu)
    obtain ⟨e, he, hmin⟩ := s.exists_min_image t hs
    have htime (f : ι) (hf : f ∈ s.erase e) : t e < t f ∧ t f < 1 := by
      obtain ⟨hne, hf'⟩ := mem_erase.mp hf
      exact ⟨lt_of_le_of_ne (hmin f hf') (fun eq => hne (inj he hf' eq).symm),
        (inside f hf').2⟩
    have rest (a : α) (ha : Wins q d (t e) a) :
        ∑ f ∈ s.erase e, |d (A f) - d (B f)| ≤ d a - d stop :=
      ih _ (erase_ssubset he) (inside e he).2 ha htime
        (inj.mono (by exact_mod_cast erase_subset e s))
        (fun f hf => active f (mem_of_mem_erase hf))
    obtain ⟨ha, hb⟩ := active e he
    rw [← Finset.add_sum_erase s (fun f => |d (A f) - d (B f)|) he]
    rcases le_total (d (B e)) (d (A e)) with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      linarith only [rest (B e) hb, h₀.mono ha (inside e he).1]
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      linarith only [rest (A e) ha, h₀.mono hb (inside e he).1]

/-- Total length of the slope jumps charged by distinct switching times. -/
theorem charge {q d : α → ℝ} {start stop : α}
    (s : Finset ι) (A B : ι → α) (t : ι → ℝ)
    (h₀ : Wins q d 0 start) (h₁ : Wins q d 1 stop)
    (inside : ∀ e ∈ s, 0 < t e ∧ t e < 1)
    (inj : Set.InjOn t ↑s)
    (active : ∀ e ∈ s, Wins q d (t e) (A e) ∧ Wins q d (t e) (B e)) :
    ∑ e ∈ s, |d (A e) - d (B e)| ≤ d start - d stop :=
  charge_from s A B t zero_lt_one h₀ h₁ inside inj active

/-- Activity at a specified point of the target. -/
def Active (q : α → β → ℝ) (d : α → ℝ) (t : ℝ) (x : β) (i : α) : Prop :=
  Wins (fun a => q a x) d t i

section

variable {q : α → β → ℝ} {d : α → ℝ} {t : ℝ} {x z y : β} {i j : α}

/-- Interpolate the two endpoint slack functions along a cone generator. -/
theorem slack (affine : ∀ a, q a x = (1 - t) * q a z + t * q a y) (a b : α) :
    q b x + t*d b - (q a x + t*d a) =
      (1-t) * (q b z + 0*d b - (q a z + 0*d a)) +
      t * (q b y + 1*d b - (q a y + 1*d a)) := by
  rw [affine a, affine b]
  ring

theorem Active.interpolate (base : Active q d 0 z i) (apex : Active q d 1 y i)
    (ht : 0 < t ∧ t < 1)
    (affine : ∀ a, q a x = (1 - t) * q a z + t * q a y) :
    Active q d t x i := by
  intro a
  apply sub_nonneg.mp
  rw [slack (d := d) affine]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2.le) (sub_nonneg.mpr (base a)))
    (mul_nonneg ht.1.le (sub_nonneg.mpr (apex a)))

/-- Equality forces both nonnegative endpoint slacks to vanish. Thus every
active competitor at the interpolation point is also active at both ends. -/
theorem Active.endpoints (base : Active q d 0 z i) (apex : Active q d 1 y i)
    (ht : 0 < t ∧ t < 1)
    (affine : ∀ a, q a x = (1 - t) * q a z + t * q a y)
    (other : Active q d t x j) :
    Active q d 0 z j ∧ Active q d 1 y j := by
  have h := sub_nonpos.mpr (other i)
  rw [slack (d := d) affine] at h
  have hz := mul_nonneg (sub_nonneg.mpr ht.2.le) (sub_nonneg.mpr (base j))
  have hy := mul_nonneg ht.1.le (sub_nonneg.mpr (apex j))
  constructor
  · have hz' := nonpos_of_mul_nonpos_right
      ((le_add_of_nonneg_right hy).trans h) (sub_pos.mpr ht.2)
    exact fun a => (sub_nonpos.mp hz').trans (base a)
  · have hy' := nonpos_of_mul_nonpos_right
      ((le_add_of_nonneg_left hz).trans h) ht.1
    exact fun a => (sub_nonpos.mp hy').trans (apex a)

end

/-- A point inside several cones incurs a total charge bounded by its
endpoint slope drop. The separation condition is checked only on comparison
bases and true apices. Distinctness of interpolation times is deduced. -/
theorem charge_at {q : α → β → ℝ} {d : α → ℝ} {x : β} {start stop : α}
    (s : Finset ι) (A B : ι → α) (t : ι → ℝ) (z y : ι → β)
    (h₀ : Active q d 0 x start) (h₁ : Active q d 1 x stop)
    (inside : ∀ e ∈ s, 0 < t e ∧ t e < 1)
    (affine : ∀ e ∈ s, ∀ i, q i x = (1-t e)*q i (z e) + t e*q i (y e))
    (base : ∀ e ∈ s, Active q d 0 (z e) (A e) ∧ Active q d 0 (z e) (B e))
    (apex : ∀ e ∈ s, Active q d 1 (y e) (A e) ∧ Active q d 1 (y e) (B e))
    (separate : ∀ e ∈ s, ∀ f ∈ s,
      Active q d 0 (z e) (A f) → Active q d 0 (z e) (B f) →
      Active q d 1 (y e) (A f) → Active q d 1 (y e) (B f) → e = f) :
    ∑ e ∈ s, |d (A e) - d (B e)| ≤ d start - d stop := by
  have active (e : ι) (he : e ∈ s) : Active q d (t e) x (A e) ∧ Active q d (t e) x (B e) :=
    ⟨(base e he).1.interpolate (apex e he).1 (inside e he) (affine e he),
     (base e he).2.interpolate (apex e he).2 (inside e he) (affine e he)⟩
  refine charge s A B t h₀ h₁ inside ?_ active
  intro e he f hf h
  have transfer (a : α) (ha : Active q d (t f) x a) :
      Active q d 0 (z e) a ∧ Active q d 1 (y e) a :=
    (base e he).1.endpoints (apex e he).1 (inside e he) (affine e he) (h.symm ▸ ha)
  obtain ⟨az, ay⟩ := transfer (A f) (active f hf).1
  obtain ⟨bz, by'⟩ := transfer (B f) (active f hf).2
  exact separate e he f hf az bz ay by'

end K3.Cone
