import LadderBox.PairSupport

/-!
# Gap labels for the degree-two source terms

Each row has either two consecutive gaps on one list or the two gaps
at a common site. Both pairs are unordered.
-/

namespace LadderBox.OrderedGaps

open Finset

variable {n k p : ℕ} {i : Fin n}

def followingSite (i : Fin n) : Fin n := ⟨min (i.val+1) (n-1), by omega⟩

def crossPair (i : Fin n) : Finset (Gap n) := {(false,i), (true,i)}

def forwardPair (b : Bool) (i : Fin n) : Finset (Gap n) :=
  {(b,i), (b,followingSite i)}

def backwardPair (b : Bool) (i : Fin n) : Finset (Gap n) :=
  {(b,i), (b,previousSite i)}

/-- Gap labels in each of the `pairSource` cases. -/
def sourcePair (k p : ℕ) (i : Fin n) (s : Source n) : Finset (Gap n) :=
  match s with
  | .base => if k = p then crossPair i else backwardPair false i
  | .u j => if i.val < k then forwardPair false j
    else if i.val < p then backwardPair false i
    else if i.val = p then crossPair i else backwardPair true i
  | .v j => if i.val < k then forwardPair true j
    else if i.val < p then crossPair i else backwardPair false i
  | .uv _ => if k ≤ i.val ∧ i.val < p then forwardPair true i else crossPair i

set_option maxHeartbeats 1200000 in
theorem support_eq_sourcePair (hkp : k ≤ p) (hpn : p ≤ n)
    {s : Source n} (h : pairSource k p i s) :
    support k p i s = sourcePair k p i s :=
  Finset.ext fun ⟨b,m⟩ => by
    cases s <;> simp only [pairSource] at h
    all_goals cases b <;>
      simp [support, side, diffPath, sourcePair, crossPair, forwardPair, backwardPair,
        previousSite, followingSite]
    all_goals split_ifs <;> simp [Fin.ext_iff] <;> omega

end LadderBox.OrderedGaps
