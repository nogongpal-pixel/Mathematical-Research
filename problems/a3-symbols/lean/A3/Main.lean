import A3.Core
import A3.Rational

/-! Direct statement over ℚ(u,v,w). The coefficient of a word belongs
to ℚ. Each of the three wedge identities holds in the fraction field. -/
namespace A3
open Alphabet

theorem rational_pairs (x : Mat) :
    RationalWedge x ↔ Pairs (fun i j => change i (fun a => change j (fun b => x a b))) :=
  (rational_iff x).trans (wedge_iff x)

/-- The homogeneous symbol space over the nine original letters. -/
def symbolSpace (k : ℕ) : Submodule ℚ SeqQ :=
  weightSpace (physicalSpace (wedgeSpace RationalWedge rational_pairs)) k

/-- The definition imposes exactly the adjacent wedges, the physical first slot
and the given length. No relations between nonconsecutive slots are added. -/
theorem mem_symbolSpace (k : ℕ) (f : SeqQ) :
    f ∈ symbolSpace k ↔
     ((∀ u v : Word, RationalWedge (fun i j => f (u ++ i :: j :: v))) ∧
       (∀ i : Letter, 3 ≤ i.val → ∀ v : Word, f (i :: v) = 0)) ∧
       (∀ w : Word, w.length ≠ k → f w = 0) := Iff.rfl

theorem symbolSpace_eq (k : ℕ) : symbolSpace k = symbols k := by
  ext f
  simp only [mem_symbolSpace, mem_symbols, rational_iff]

/-- The coefficient coordinates after the tensorwise change of basis. -/
noncomputable def symbolEquiv (k : ℕ) :
    symbolSpace k ≃ₗ[ℚ] (NormalWords Normal k → ℚ) :=
  (transport (wedgeSpace RationalWedge rational_pairs) rational_pairs k).trans
    (normalEquiv space Normal k unique_normal (extend_homogeneous k))

theorem finite_symbolSpace (k : ℕ) : Module.Finite ℚ (symbolSpace k) :=
  symbolSpace_eq k ▸ symbols_finite k

/-- He, Li and Yang, JHEP 06 (2021) 119, §2.4, after Eq. (2.20).
The last exponent is signed, including the value −1 when k = 1. -/
theorem conjecture (k : ℕ) (hk : 1 ≤ k) :
    (Module.finrank ℚ (symbolSpace k) : ℚ) =
      3/2 * 4^(k-1) + 2 * 3^(k-1) - (2 : ℚ)^((k : ℤ)-2) := by
  cases k with
  | zero => omega
  | succ n =>
    rw [symbolSpace_eq, he_li_yang, Nat.succ_sub_one,
      show ((n+1 : ℕ) : ℤ)-2 = (n : ℤ)-1 by omega,
      zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast, zpow_one]

end A3
