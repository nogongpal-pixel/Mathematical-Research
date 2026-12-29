import TimeCancel
import SlackCancel

/-!
# A static entropy criterion for the greedy law

For an exactly normalized density the Euler factors from the diagonal
and time coordinates cancel. A pointwise lower bound on the density
controls the missing factors of the initial moment at the end of the walk.
-/
namespace QueensGreedy
open QueensGrowth QueensPerm QueensChain QueensUpper QueensMass QueensPadding

variable {k b m x : Nat} {c : Int} {f : Density k}

def StaticAt (f : Density k) (c : Int) (b x : Nat) : Prop :=
  x^(k*f.D) * (((b+1)^(b+1))^(3*(k*f.D))) * (initialMoment f * slackMoment f c) ≤
    2^(k*f.D) * ((b^(b+1))^(3*(k*f.D))) * f.D^(3*(k*f.D))

private theorem weight_floor (f : Density k) :
    f.D^sumW f ≤ initialMoment f * ((2*k)^3)^sumW f := by
  rw [initialMoment,moment_map,sumW,← mult_power,← mult_power,← mult_mul]
  apply mult_mono
  intro e he
  rw [← Nat.mul_pow]
  exact Nat.pow_le_pow_left (f.lower e he) _

private theorem split_thirds (a k R : Nat) :
    (a^(3*R))^k = (a^k)^R * a^(2*k*R) := by
  rw [← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_add]
  congr 1
  rw [Nat.mul_right_comm 3, Nat.mul_assoc 2, Nat.mul_assoc 3]
  omega

private theorem power_swap (a k R : Nat) : (a^R)^k = (a^k)^R := by
  rw [← Nat.pow_mul,Nat.mul_comm,Nat.pow_mul]

private theorem static_slack (hk : 0 < k) (hc : c=0 ∨ c=1) (hs : Strict f c) (hb : 0<b)
    (sum : sumW f = k*f.D) (stat : StaticAt f c b x) :
    (x^k)^(k*f.D) * (((b+1)^(b+1))^k)^(k*f.D) *
      initialMoment f ^ k * (k*f.D)^(2*steps k*(k*f.D)) * cost f c ≤
    (2^k)^(k*f.D) * ((b^(b+1))^k)^(k*f.D) *
      (f.D^k)^(k*f.D) * fact (k*f.D)^(4*k) := by
  have slack := slack_cancel hk hc hs hb
  rw [sum,show 4*k*f.D - 2*(k*f.D) = 2*(k*f.D) by rw [Nat.mul_assoc]; omega,
    ← Nat.pow_mul f.D (2*(k*f.D)) k,
    show 2*(k*f.D)*k = 2*k*(k*f.D) by ac_rfl] at slack
  have statk := Nat.pow_le_pow_left stat k
  rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow (initialMoment f), Nat.mul_pow, Nat.mul_pow,
    split_thirds, split_thirds, split_thirds, power_swap x, power_swap 2] at statk
  have sp : 0 < slackMoment f c :=
    mult_pos fun d _ => Nat.pow_pos (Nat.sub_pos_of_lt (hs d))
  apply Nat.le_of_mul_le_mul_right
    (c := slackMoment f c ^ k * ((b+1)^(b+1))^(2*k*(k*f.D)) *
      (b^(b+1))^(2*k*(k*f.D)) * f.D^(2*k*(k*f.D))) _
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos sp)
      (Nat.pow_pos (Nat.pow_pos (Nat.succ_pos _)))) (Nat.pow_pos (Nat.pow_pos hb)))
      (Nat.pow_pos f.pos))
  refine Nat.le_trans (Nat.le_of_eq ?_)
    (Nat.le_trans (Nat.mul_le_mul statk slack) (Nat.le_of_eq ?_)) <;> ac_rfl

private theorem static_tail (hk : 0 < k) (hc : c=0 ∨ c=1) (hs : Strict f c) (hb : 0<b)
    (sum : sumW f = k*f.D) (stat : StaticAt f c b x) :
    (x^k)^(k*f.D) * (((b+1)^(b+1))^k)^(k*f.D) *
      initialMoment f ^ steps k * (k*f.D)^(2*steps k*(k*f.D)) * cost f c ≤
    (2^k)^(k*f.D) * ((b^(b+1))^k)^(k*f.D) * (f.D^steps k)^(k*f.D) *
      fact (k*f.D)^(4*k) * (((2*k)^3)^loss k)^(k*f.D) := by
  have main := static_slack hk hc hs hb sum stat
  have tail := Nat.pow_le_pow_left (weight_floor f) (loss k)
  rw [sum,Nat.mul_pow,power_swap f.D,power_swap ((2*k)^3)] at tail
  rw [show initialMoment f ^ k = initialMoment f ^ steps k * initialMoment f ^ loss k by
        rw [← Nat.pow_add,step_sum],
      show f.D^k = f.D^steps k * f.D^loss k by rw [← Nat.pow_add,step_sum],
      Nat.mul_pow (f.D^steps k)] at main
  apply Nat.le_of_mul_le_mul_right (c := (f.D^loss k)^(k*f.D)) _
    (Nat.pow_pos (Nat.pow_pos f.pos))
  refine Nat.le_trans (Nat.mul_le_mul_left _ tail) ?_
  refine Nat.le_trans (Nat.le_of_eq ?_)
    (Nat.le_trans (Nat.mul_le_mul_right ((((2*k)^3)^loss k)^(k*f.D)) main)
      (Nat.le_of_eq ?_)) <;> ac_rfl

private def timeLeft (k b : Nat) :=
  fact (steps k) * k^(steps k) * (width k)^(steps k) * (b^(b+1))^k *
    ((2*k)^3)^(loss k)

private def timeRight (k b : Nat) :=
  (falling k (steps k))^2 * (width k-1)^(steps k) * ((b+1)^(b+1))^k

private theorem static_times (hk : 0 < k) (hc : c=0 ∨ c=1) (hs : Strict f c) (hb : 0<b)
    (sum : sumW f = k*f.D) (stat : StaticAt f c b x) :
    ((x^k * fact (steps k))^(k*f.D) * (baseEnergy f * cost f c)) *
      timeRight k b ^ (k*f.D) ≤
    ((2^k)^(k*f.D) * (floorProduct f ^ sumW f * fact (k*f.D)^(4*k))) *
      timeLeft k b ^ (k*f.D) := by
  have main := static_tail hk hc hs hb sum stat
  have base :
      baseEnergy f = (width k ^ steps k)^(k*f.D) *
        ((k ^ steps k)^(k*f.D) * (k ^ steps k)^(k*f.D)) *
        (k*f.D)^(2*steps k*(k*f.D)) * initialMoment f ^ steps k := by
    rw [baseEnergy,sum,Nat.mul_pow,power_swap (unit f),unit,coefficient,
      Nat.pow_mul (k*f.D) (2*steps k),Nat.pow_mul (k*f.D) 2 (steps k), Nat.pow_two k]
    simp only [Nat.mul_pow]
    ac_rfl
  rw [base,floorProduct,sum,timeRight,timeLeft]
  let P := fact (steps k) * width k ^ steps k * k ^ steps k * k ^ steps k *
      (falling k (steps k))^2 * (width k-1)^steps k
  refine Nat.le_trans (Nat.le_of_eq ?_)
    (Nat.le_trans (Nat.mul_le_mul_right (P^(k*f.D)) main) (Nat.le_of_eq ?_)) <;>
    simp only [P,Nat.mul_pow] <;> ac_rfl

private theorem transfer {L H P Q A R j : Nat}
    (hp : 0 < P) (h : L * Q^R ≤ H * P^R) (t : P^j ≤ A * Q^j) :
    L^j ≤ A^R * H^j := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := R) (Nat.pow_pos (n := j) hp))
  refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left t R)) ?_
  rw [Nat.mul_pow, power_swap Q]
  have cmp := Nat.pow_le_pow_left h j
  rw [Nat.mul_pow,Nat.mul_pow,power_swap P] at cmp
  refine Nat.le_trans (Nat.le_of_eq ?_)
    (Nat.le_trans (Nat.mul_le_mul_left (A^R) cmp) (Nat.le_of_eq ?_)) <;> ac_rfl

theorem energy_static (hc : c=0 ∨ c=1) (hs : Strict f c) (hb : 0<b) (hm : 0<m)
    (large : 2^(192*m) ≤ k) (sum : sumW f = k*f.D) (stat : StaticAt f c b x) :
    EnergyAt f c m ((x^k)^(8*m)) := by
  have hk : 0 < k := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) large
  have hw : 0 < width k := by unfold width; omega
  have hp : 0 < timeLeft k b :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (fact_pos _) (Nat.pow_pos hk)) (Nat.pow_pos hw))
      (Nat.pow_pos (Nat.pow_pos hb))) (Nat.pow_pos (Nat.pow_pos (by omega)))
  have main := transfer hp (static_times hk hc hs hb sum stat) (time_cancel hb hm large)
  unfold EnergyAt
  rw [← Nat.mul_pow,power_swap (x^k * fact (steps k)),Nat.mul_pow (2^(k/4)),power_swap (2^k)]
  rw [Nat.mul_pow,Nat.mul_pow ((2^k)^(k*f.D)),← Nat.mul_assoc ((2^(k/4))^(k*f.D)) _ _] at main
  exact main

#print axioms energy_static
end QueensGreedy
