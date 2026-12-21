import LadderBox.SingletonPath
import LadderBox.SingletonKind

/-!
# Unique source terms for the single-gap faces
-/

namespace LadderBox.OrderedGaps

open Finset

variable {n k p : ℕ} {i j : Fin n}

/-- `off` is assigned the base term as a placeholder. All uses of this
choice are guarded by a test for a nontrivial singleton. -/
def singletonSource (k p : ℕ) (a : Gap n) : Source n :=
  let i := a.2
  if a.1 then
    if i.val + 1 = p then (if k = p then .v i else .uv i)
    else if i.val = p then .u i else .base
  else
    if i.val + 1 = k then .u i
    else if i.val = k then (if k = p then .v i else .base)
    else if k < i.val ∧ i.val < p then .u (previousSite i) else .base

theorem singletonSource_mem (k p : ℕ) (a : Gap n) :
    singletonSource k p a ∈ sources a.2 :=
  have hp : previousSite a.2 ≤ a.2 := Nat.sub_le _ _
  by
    simp only [singletonSource]
    split_ifs <;> simp [hp]

set_option maxHeartbeats 1200000 in
theorem support_singleton_iff (hkp : k ≤ p) (hpn : p ≤ n) (a : Gap n)
    {s : Source n} (hs : s ∈ sources i) :
    support k p i s = {a} ↔ a.2 = i ∧ singletonKind k p a ≠ .off ∧
      s = singletonSource k p a := by
  cases a with
  | mk b v =>
    cases s <;> simp only [base_mem, u_mem, v_mem, uv_mem] at hs
    all_goals
      cases b <;> simp (disch := assumption) [support_singleton_split, side,
        posPath_empty, posPath_singleton, diffPath_empty, diffPath_singleton (hkp.trans hpn),
        diffPath_singleton hpn, singletonKind, singletonSource]
    all_goals split_ifs <;> simp [Fin.ext_iff, previousSite] <;> omega

end LadderBox.OrderedGaps
