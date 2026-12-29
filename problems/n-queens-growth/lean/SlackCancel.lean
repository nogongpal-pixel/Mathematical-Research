import SlackEuler
import WeightFactorial

/-!
# Factorial cancellation for the deterministic diagonal contribution

At a label of load ℓ compare the two factorials at kD and k(D−ℓ).
The label loads add to 2S. The complementary exponents sum to
4kD−2S and therefore give a single common power of k that cancels.
-/
namespace QueensGreedy
open QueensOrient QueensChain QueensPerm QueensUpper QueensMass QueensPadding
open QueensGrowth (loss steps step_sum)

variable {k b : Nat} {c : Int} {f : Density k}

def slackMoment (f : Density k) (c : Int) :=
  mult (indices (2*k)) (fun d => (f.D-load f c d)^(f.D-load f c d))

theorem slack_balance (hc : c=0 ∨ c=1) (strict : Strict f c) :
    total (indices (2*k)) (fun d => f.D-load f c d) + 2*sumW f = 4*k*f.D := by
  rw [← load_sum hc,← total_add]
  rw [total_congr (g:=fun _ => f.D) (fun d _ => Nat.sub_add_cancel (Nat.le_of_lt (strict d))),
    total_const, indices_length, show 2*(2*k) = 4*k by omega]

private theorem slack_power (hc : c=0 ∨ c=1) (strict : Strict f c) :
    mult (indices (2*k)) (fun d => (k*(f.D-load f c d))^(k*(f.D-load f c d))) =
    (k^(4*k*f.D-2*sumW f))^k * (slackMoment f c)^k := by
  have balance := slack_balance hc strict
  have eq : total (indices (2*k)) (fun d => f.D-load f c d) = 4*k*f.D-2*sumW f := by
    omega
  rw [← eq,← mult_power,slackMoment,← power_product,← power_product,← mult_mul]
  apply mult_congr
  intro d _
  generalize f.D-load f c d = s
  rw [Nat.mul_pow k s, Nat.mul_comm k s, Nat.pow_mul k s k, Nat.pow_mul s s k]

private theorem load_power (hc : c=0 ∨ c=1) (f : Density k) (v : Nat) :
    mult (indices (2*k)) (fun d => v^(k*load f c d)) = v^(2*k*sumW f) := by
  rw [show 2*k*sumW f = k*(2*sumW f) by ac_rfl, Nat.pow_mul,← load_sum hc,← mult_power]
  exact mult_congr fun _ _ => Nat.pow_mul _ _ _

private theorem raw_factorial (hk : 0 < k) (hc : c=0 ∨ c=1) (strict : Strict f c)
    (hb : 0 < b) :
    (b^(b+1))^(2*k*sumW f) * ((k*f.D)^(k*f.D))^(4*k) * slackFactorial f c ≤
    ((b+1)^(b+1))^(2*k*sumW f) * ((k^(4*k*f.D-2*sumW f))^k * (slackMoment f c)^k) *
      fact (k*f.D)^(4*k) := by
  have one (d : Int) :
      (b^(b+1))^(k*load f c d) * (k*f.D)^(k*f.D) * fact (k*(f.D-load f c d)) ≤
      ((b+1)^(b+1))^(k*load f c d) * (k*(f.D-load f c d))^(k*(f.D-load f c d)) *
        fact (k*f.D) := by
    have st := strict d
    have adj := euler_factorial (j:=k*(f.D-load f c d)) (R:=k*f.D) (b:=b)
      (Nat.mul_pos hk (by omega)) (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) hb
    have reduce : k*f.D - k*(f.D-load f c d) = k*load f c d := by
      rw [← Nat.mul_sub,show f.D-(f.D-load f c d) = load f c d by omega]
    rw [reduce] at adj
    exact adj
  have all := mult_mono (xs:=indices (2*k)) (fun d _ => one d)
  rw [mult_mul,mult_mul,mult_mul,mult_mul,mult_const,mult_const,indices_length,
    show 2*(2*k)=4*k by omega,load_power hc,load_power hc,slack_power hc strict] at all
  exact all

private theorem exponent_balance {D S : Nat} (le : 2*S ≤ 4*k*D) :
    2*steps k*S + loss k*(2*S) + (4*k*D-2*S)*k = (k*D)*(4*k) := by
  calc
    _ = (steps k + loss k)*(2*S) + (4*k*D-2*S)*k := by rw [Nat.add_mul]; ac_rfl
    _ = _ := by
      rw [step_sum,Nat.mul_comm k (2*S),← Nat.add_mul,Nat.add_sub_of_le le]
      ac_rfl

theorem slack_cancel (hk : 0 < k) (hc : c=0 ∨ c=1) (strict : Strict f c) (hb : 0 < b) :
    (k*f.D)^(2*steps k*sumW f) * (f.D^(4*k*f.D-2*sumW f))^k *
      (b^(b+1))^(2*k*sumW f) * cost f c ≤
    slackMoment f c ^ k * ((b+1)^(b+1))^(2*k*sumW f) * fact (k*f.D)^(4*k) := by
  have balance := slack_balance hc strict
  have le : 2*sumW f ≤ 4*k*f.D := by omega
  have powers :
      (k*f.D)^(2*steps k*sumW f) * (k*f.D)^(loss k*(2*sumW f)) *
      ((f.D^(4*k*f.D-2*sumW f))^k * (k^(4*k*f.D-2*sumW f))^k) =
      ((k*f.D)^(k*f.D))^(4*k) := by
    rw [← Nat.mul_pow (f.D^(4*k*f.D-2*sumW f)),← Nat.mul_pow f.D k,Nat.mul_comm f.D k,
      ← Nat.pow_mul (k*f.D) (4*k*f.D-2*sumW f) k,← Nat.pow_add,← Nat.pow_add,
      exponent_balance le,Nat.pow_mul (k*f.D) (k*f.D) (4*k)]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=k) (Nat.pow_pos (n:=4*k*f.D-2*sumW f) hk))
  have h := raw_factorial hk hc strict hb
  rw [← powers] at h
  unfold cost
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans h (Nat.le_of_eq ?_)) <;> ac_rfl

#print axioms slack_cancel
end QueensGreedy
