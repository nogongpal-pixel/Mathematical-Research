import Four.W4Fermat
import Four.W4Ord
import Four.W4Color

/-! # The three weight-four identities in the prime field -/

namespace Four.WeightFour
open Four.Arithmetic Four.Linear
variable {p : ℕ} [Fact p.Prime]

/-- All rows used by the three certificates hold for the original vector. -/
theorem certificate_rows (hp : 5 < p) :
    equations (evalVec p) cert1 ∧ equations (evalVec p) cert2 ∧ equations (evalVec p) cert3 := by
  obtain ⟨hu,hv,hw,_,hz,_⟩ := component_rows hp
  rw [evalVec_eq_Wvec hp]
  exact ⟨rows1 hp hv, rows2 hp hu hv hw hz, rows3 hp hu hv hw hz⟩

/-- The double-sum identity for every prime greater than five. -/
theorem double_sum_all (hp : 5 < p) :
    4 * H2 p 1 3 2 0 = 2 * H2 p 1 3 0 0 - H1 p 4 1 :=
  double_sum hp (certificate_rows hp).1

/-- The first new triple-sum identity. -/
theorem triple_first_all (hp : 5 < p) :
    36 * H3 p 1 1 2 1 2 1 =
      -4 * H3 p 1 1 2 0 0 0 - 2 * H2 p 1 3 0 0 + 2 * H1 p 4 1 - H1 p 2 1 ^ 2 :=
  triple_first hp (certificate_rows hp).2.1

/-- The second new triple-sum identity. -/
theorem triple_second_all (hp : 5 < p) :
    72 * H3 p 1 1 2 1 2 3 =
      40 * H3 p 1 1 2 0 0 0 + 32 * H2 p 1 3 0 0 + H1 p 4 1 + 10 * H1 p 2 1 ^ 2 :=
  triple_second hp (certificate_rows hp).2.2

/-- Weight four at level four, including p = 7 and both prime residue classes. -/
theorem weight_four (hp : 5 < p) :
    4 * H2 p 1 3 2 0 = 2 * H2 p 1 3 0 0 - H1 p 4 1 ∧
    36 * H3 p 1 1 2 1 2 1 =
      -4 * H3 p 1 1 2 0 0 0 - 2 * H2 p 1 3 0 0 + 2 * H1 p 4 1 - H1 p 2 1 ^ 2 ∧
    72 * H3 p 1 1 2 1 2 3 =
      40 * H3 p 1 1 2 0 0 0 + 32 * H2 p 1 3 0 0 + H1 p 4 1 + 10 * H1 p 2 1 ^ 2 :=
  ⟨double_sum_all hp, triple_first_all hp,
    triple_second_all hp⟩

end Four.WeightFour
