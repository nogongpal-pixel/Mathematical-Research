module

public import MirrorPeriods.Index.Fractions
public import MirrorPeriods.Index.Box

/-!
# Auxiliary relation along every sufficiently long list of exponents
-/

@[expose] public section
namespace MirrorPeriods.Index

open Polynomial

/-- State after deleting i outer pairs of exponents. -/
def stage (e k i : ℕ) := exactState (e+i) (k-i)

variable {e i k j : ℕ} {h c : ℤ}

theorem stage_step (hi : i < k) :
    stage e k i = step (stage e k (i+1)) (syl (e+i)) := by
  rw [stage, stage, show k-i = k-(i+1)+1 by omega, exact_succ,
    Nat.add_assoc e i 1]

theorem stage_zero (e k : ℕ) : stage e k 0 = exactState e k := by
  simp [stage]

theorem stage_unit (hp : h ∣ c*(exactState e k).P+1) (hi : i ≤ k) :
    InvertibleMod h (stage e k i).P := by
  induction i with
  | zero =>
    rw [stage_zero]
    refine ⟨-c, Int.modEq_iff_dvd.mpr ?_⟩
    rwa [mul_neg, sub_neg_eq_add, add_comm, mul_comm _ c]
  | succ i ih =>
    have h1 := ih (Nat.le_of_succ_le hi)
    rw [stage_step hi] at h1
    exact h1.left.left

theorem represents_stage (hp : h ∣ c*(exactState e k).P+1)
    (hg : h ∣ charge (syl e) (exactState e k) * (exactState e k).g - 1) (hi : i ≤ k) :
    Represents h (charge (syl e) (exactState e k)) (fraction c e i)
      (syl (e+i)) (stage e k i) := by
  induction i with
  | zero => simpa only [fraction, stage_zero, Nat.add_zero] using represents_start hp hg
  | succ i ih =>
    have hi' := Nat.le_of_succ_le hi
    have hm := ih hi'
    have hu := stage_unit hp hi'
    rw [stage_step hi] at hm hu
    exact hm.pull hu

def sample (e k j : ℕ) (i : Box (2^j)) : ℤ :=
  let v := stage e k (3*j)
  mon v.P (v.P-v.g) (stage e k (4*j)).P i

theorem orbit_aux (c : ℤ) (e j : ℕ) :
    ∃ a : Box (2^j) → ℤ, (∃ i, a i ≠ 0) ∧ ∀ {k : ℕ} {h : ℤ},
      4*j ≤ k → h ∣ c*(exactState e k).P+1 →
      h ∣ charge (syl e) (exactState e k) * (exactState e k).g - 1 →
      h ∣ ∑ i, a i * sample e k j i := by
  have hf : Low (2*(2^j)^3) (fraction c e (3*j)) := by
    rw [← pow_mul, mul_comm j]
    exact low _ _ _
  have hs : Low (2*(2^j)^4) (fraction c e (4*j)) := by
    rw [← pow_mul, mul_comm j]
    exact low _ _ _
  obtain ⟨a,hn,ha⟩ := auxiliary (pow_pos (by decide : 0 < 2) j) hf.p
    ((natDegree_sub_le _ _).trans (max_le hf.p hf.g)) hs.p hf.den hs.den
  refine ⟨a, hn, ?_⟩
  intro k h hlen hp hg
  have hf' := represents_stage hp hg (show 3*j ≤ k by omega)
  have hs' := represents_stage hp hg hlen
  refine ha hf'.unit hs'.unit hf'.p ?_ hs'.p
  rw [mul_sub, eval_sub]
  exact hf'.p.sub hf'.g

end MirrorPeriods.Index
