import A3.Alphabet
import A3.Transport
import A3.Unique
import A3.Extension

/-! The He–Li–Yang dimension formula in the original alphabet.
The adjacent-pair condition here uses the polynomial numerator of the
wedge. A separate module identifies it with the dlog test on the regular locus. -/

namespace A3
open Alphabet

/-- The space of weight-k formal symbols with physical first entries. -/
def symbols (k : ℕ) : Submodule ℚ SeqQ :=
  weightSpace (physicalSpace (wedgeSpace Wedge wedge_iff)) k

theorem mem_symbols (f : SeqQ) (k : ℕ) :
    f ∈ symbols k ↔
    ((∀ u v : Word, Wedge (fun i j => f (u ++ i :: j :: v))) ∧
     (∀ i : Letter, 3 ≤ i.val → ∀ v : Word, f (i :: v) = 0)) ∧
    (∀ w : Word, w.length ≠ k → f w = 0) := Iff.rfl

/-- Restriction to normal words after changing the letter basis, with explicit inverse. -/
noncomputable def coordinates (k : ℕ) :
    symbols k ≃ₗ[ℚ] (NormalWords Normal k → ℚ) :=
  (transport (wedgeSpace Wedge wedge_iff) wedge_iff k).trans
    (normalEquiv space Normal k unique_normal (extend_homogeneous k))

theorem symbols_finite (k : ℕ) : Module.Finite ℚ (symbols k) :=
  letI := Fintype.ofFinite (NormalWords Normal k)
  Module.Finite.of_surjective (coordinates k).symm.toLinearMap (coordinates k).symm.surjective

/-- The integer form avoids division and subtraction at the first weight. -/
theorem dimension (n : ℕ) :
    2 * Module.finrank ℚ (symbols (n+1)) + 2^n = 3 * 4^n + 4 * 3^n := by
  unfold symbols
  rw [finrank_transport _ wedge_iff]
  exact finrank_of_normal space n unique_normal (extend_homogeneous (n+1))

/-- The original closed formula at weight n + 1, written over the rationals. -/
theorem he_li_yang (n : ℕ) :
    (Module.finrank ℚ (symbols (n+1)) : ℚ) =
      3/2 * 4^n + 2 * 3^n - 2^n / 2 := by
  have h : 2 * (Module.finrank ℚ (symbols (n+1)) : ℚ) + 2^n =
      3 * 4^n + 4 * 3^n := by exact_mod_cast dimension n
  linear_combination h / 2

end A3
