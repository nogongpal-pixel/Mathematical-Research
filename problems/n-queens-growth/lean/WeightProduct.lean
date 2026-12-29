import WeightLabels

/-!
# Expanding the two deterministic products in the greedy estimate

The denominator of the inverse-probability estimate factors exactly
into the moment of the initial weights and a common power of the unit.
The numerator uses the stopping threshold without taking its maximum
with the denominator. This gives a lower bound on the actual product.
-/

namespace QueensGreedy
open QueensGeometry QueensOrient QueensChain QueensUpper QueensMass QueensPadding
open QueensGrowth (steps loss width step_sum moment)
open QueensWalk (weightedProduct)
open QueensPerm (fact)

variable {k : Nat} {c : Int}

private theorem filter_mult {α : Type} (xs : List α) (p : α → Bool) (g : α → Nat) :
    mult xs (fun x => if p x then g x else 1) = mult (xs.filter p) g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h,ih]

theorem restrict_product (f : Density k) (a : Nat → Cell → Nat) :
    weightedProduct k (reference f) a =
      mult (List.range (steps k)) (fun i => mult (edges k) (fun e => a i e ^ f.w e)) := by
  have split : List.range k =
      List.range (steps k) ++ (List.range (loss k)).map (fun j => steps k+j) := by
    rw [← List.range_add, step_sum]
  unfold weightedProduct
  rw [split,mult_append]
  have tail : mult ((List.range (loss k)).map (fun j => steps k+j))
      (fun i => mult (grid k) (fun e => a i e ^ reference f i e)) = 1 := by
    rw [mult_map]
    have late (j : Nat) : ¬ steps k+j < steps k := by omega
    simp [reference,mult_const,late]
  rw [tail,Nat.mul_one]
  apply mult_congr
  intro i hi
  have lt := List.mem_range.mp hi
  rw [edges, ← filter_mult]
  apply mult_congr
  intro e he
  simp only [reference,edges,List.mem_filter,he,lt,true_and]
  split <;> simp_all

def initialMoment (f : Density k) := moment ((edges k).map f.w)
def baseEnergy (f : Density k) := (unit f ^ sumW f * initialMoment f)^(steps k)

theorem base_product (f : Density k) :
    weightedProduct k (reference f) (base f) = baseEnergy f := by
  rw [restrict_product,baseEnergy,initialMoment,moment_map,sumW,← mult_power,← mult_mul]
  have eq : ∀ i ∈ List.range (steps k),
      mult (edges k) (fun e => base f i e ^ f.w e) =
        mult (edges k) (fun e => unit f ^ f.w e * f.w e ^ f.w e) := by
    intro i _
    apply mult_congr
    intro e he
    rw [base,Nat.max_eq_right (weight_pos f he),Nat.mul_pow]
  rw [mult_congr eq,mult_const,List.length_range]

def falling (x s : Nat) := mult (List.range s) (fun i => x-i)

theorem falling_fact {s : Nat} (h : s ≤ k) : falling k s * fact (k-s) = fact k := by
  unfold falling
  induction s with
  | zero => simp
  | succ s ih =>
    rw [mult_succ,Nat.mul_assoc,← show fact (k-s) = (k-s) * fact (k-(s+1)) by
      have e : k-s = k-(s+1)+1 := by omega
      rw [e,fact]]
    exact ih (by omega)

def floorProduct (f : Density k) :=
  ((width k-1)*k*f.D)^(steps k) * (falling k (steps k))^2

def byLabel (f : Density k) (c : Int) (d : Int) :=
  mult (List.range (steps k)) (fun i => residual f c i d)

def residualProduct (f : Density k) (c : Int) :=
  mult (indices (2*k)) (fun d => byLabel f c d ^ load f c d)

theorem lower_product (hc : c=0 ∨ c=1) (f : Density k) :
    floorProduct f ^ sumW f * residualProduct f c ≤
      weightedProduct k (reference f) (lower f c) := by
  have floor : floorProduct f = mult (List.range (steps k)) (floorTerm f) := by
    unfold floorProduct falling floorTerm
    rw [mult_mul,mult_const,List.length_range,power_product]
  have labels : residualProduct f c = mult (List.range (steps k)) (fun i =>
      mult (indices (2*k)) (fun d => residual f c i d ^ load f c d)) := by
    rw [swap_product _ _ (fun i d => residual f c i d ^ load f c d)]
    exact mult_congr fun _ _ => (power_product _ _ _).symm
  rw [restrict_product,floor,labels,← power_product,← mult_mul]
  apply mult_mono
  intro i _
  rw [← denominator_product hc,sumW,← mult_power,← mult_mul]
  apply mult_mono
  intro e he
  rw [← Nat.mul_pow,lower,if_pos he]
  exact Nat.pow_le_pow_left (Nat.le_max_right _ _) _

#print axioms lower_product
end QueensGreedy
