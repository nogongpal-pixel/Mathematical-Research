import Four.W4IndependentDimension
import Four.W4RankOrd

/-! # Weight four, projected ranks before and after the three relations

The input system consists of the elementary rows. The enlarged system
adds just the three displayed consequences, without needing the other
coordinates of the change-of-variable formulas.
-/
noncomputable section
namespace Four.WeightFour.Projection

/-- Rank left in the double columns after eliminating the triple columns. -/
def doubleRank (K : Type*) [Field K] (e : Bool) :=
  systemRank K 240 e - systemRank K 192 e

def RankTable (K : Type*) [Field K] : Prop :=
  systemRank K 240 false = 235 ∧ systemRank K 240 true = 238 ∧
  systemRank K 192 false = 189 ∧ systemRank K 192 true = 191 ∧
  doubleRank K false = 46 ∧ doubleRank K true = 47

theorem projected_ranks {K : Type*} [Field K] (h2 : (2:K) ≠ 0) (h3 : (3:K) ≠ 0) :
    RankTable K := by
  obtain ⟨a,b,c,d⟩ := dimensions h2 h3 (fun _ => pivots_determined h2 h3)
  exact ⟨a,b,c,d,by rw [doubleRank, a, c],by rw [doubleRank, b, d]⟩

theorem projected_ranks_rat : RankTable ℚ :=
  projected_ranks (by norm_num) (by norm_num)

/-- The rank gain holds uniformly, including the smallest prime p = 7. -/
theorem projected_ranks_prime {p : ℕ} [Fact p.Prime] (hp : 5 < p) :
    RankTable (ZMod p) := by
  have nz : ∀ n : ℕ, 0 < n → n < p → (n : ZMod p) ≠ 0 := fun n hn hnp =>
    fun hnz => Nat.not_dvd_of_pos_of_lt hn hnp ((ZMod.natCast_eq_zero_iff n p).mp hnz)
  exact projected_ranks (by simpa using nz 2 (by decide) (by omega))
    (by simpa using nz 3 (by decide) (by omega))

end Four.WeightFour.Projection
end
