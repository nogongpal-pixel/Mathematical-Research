import QProof.GaussFour
import QProof.CenterSymm
import QProof.CenterFinite

namespace DK72

/-- Unconditional subfamilies of Conjecture 7.2. -/
theorem verified_rectangles (m n : ℕ)
    (h : min m n ≤ 4 ∨ (m ≤ 10 ∧ n ≤ 10)) : Unimodal (F m n) :=
  h.elim (fun _hs =>
    if hm : m = 4 then hm.symm ▸ unimodal_four n
    else if hn : n = 4 then by rw [F_symm, hn]; exact unimodal_four m
    else either_short m n (by omega))
    (fun hf => Finite.square m hf.1 n hf.2)

end DK72
