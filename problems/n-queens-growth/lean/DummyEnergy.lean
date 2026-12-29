import Product
import DummyPerm

/-!
# Exact separation of the auxiliary contribution to the entropy

For N ordered histories, slack d counts the histories in which the real
matching does not use label d. The moment of the dummy marginals equals
the moment of the slacks divided by (2k)^(2kN). Cross multiplication
also covers an empty sample space, with the convention 0^0 = 1.
-/
namespace QueensUpper
open QueensPadding QueensGeometry QueensOrient QueensChain QueensMass QueensAMGM

variable {α β : Type} {k : Nat} {c d a : Int}

def slack (k : Nat) (c d : Int) := (ordered k c).length - realLoad k c d
def realEnergy (k : Nat) (c : Int) :=
  QueensGrowth.moment ((edges k).map (fun p => marginal k c (.inl p)))
def slackEnergy (k : Nat) (c : Int) :=
  QueensGrowth.moment ((indices (2*k)).map (slack k c))

theorem slack_sum (hc : c=0 ∨ c=1) (hd : d ∈ indices (2*k)) :
    total (indices k) (fun a => marginal k c (.inr (a,d))) = slack k c d := by
  unfold slack
  have := label_split hc hd
  omega

theorem dummy_slack (hc : c=0 ∨ c=1) (ha : a ∈ indices k) (hd : d ∈ indices (2*k)) :
    2*k*marginal k c (.inr (a,d)) = slack k c d := by
  rw [← slack_sum hc hd, total_congr (fun x hx => dummy_symm hc hx ha d),
      total_const,indices_length]

theorem total_append (X Y : List α) (f : α → Nat) : total (X++Y) f = total X f + total Y f := by
  simp only [total,List.map_append,sum_append]

theorem aux_total (hc : c=0 ∨ c=1) (k : Nat) :
    total (auxPool k) (fun p => marginal k c (.inr p)) = (ordered k c).length * (2*k) := by
  have eq := marginal_linear hc k (fun e => (dummies e).length)
  rw [pool,total_append,total_map,total_map] at eq
  simp only [dummies,List.length_nil,List.length_cons,Nat.mul_zero,Nat.mul_one,
    total_const,Nat.zero_add] at eq
  rw [eq, ← total_const]
  apply total_congr
  intro X hX
  have h := (ordered_perfect hc hX).aux.length_eq
  rw [indices_length] at h
  rw [← h]
  have l (xs : List AugEdge) :
      total xs (fun e => (dummies e).length) = (xs.flatMap dummies).length := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [total_cons,List.flatMap_cons,List.length_append,ih]
  exact l X

theorem slack_total (hc : c=0 ∨ c=1) (k : Nat) :
    total (indices (2*k)) (slack k c) = (ordered k c).length * (2*k) := by
  rw [← aux_total hc k, auxPool, total_flatMap]
  simp only [total_map]
  rw [interchange]
  exact total_congr (fun _ h => (slack_sum hc h).symm)

theorem mult_append (X Y : List α) (f : α → Nat) : mult (X++Y) f = mult X f * mult Y f := by
  simp only [mult,List.map_append,prod_append]

theorem mult_map (xs : List α) (f : α → β) (g : β → Nat) :
    mult (xs.map f) g = mult xs (fun x => g (f x)) := by
  simp only [mult,List.map_map,Function.comp_def]

theorem mult_flatMap (L : List α) (f : α → List β) (g : β → Nat) :
    mult (L.flatMap f) g = mult L (fun x => mult (f x) g) := by
  induction L with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,mult_cons,mult_append,ih]

theorem moment_map (xs : List α) (f : α → Nat) :
    QueensGrowth.moment (xs.map f) = mult xs (fun x => f x ^ f x) := by
  simp only [QueensGrowth.moment,mult,List.map_map,Function.comp_def]

theorem aux_energy (hc : c=0 ∨ c=1) (k : Nat) :
    mult (auxPool k) (fun p => marginal k c (.inr p) ^ marginal k c (.inr p)) *
      (2*k)^((ordered k c).length*(2*k)) = slackEnergy k c := by
  rw [← aux_total hc k, ← mult_power, ← mult_mul, slackEnergy,moment_map,
      auxPool,mult_flatMap]
  simp only [mult_map]
  rw [swap_product]
  apply mult_congr
  intro d hd
  have sum := slack_sum hc hd
  calc
    _ = mult (indices k) (fun a => slack k c d ^ marginal k c (.inr (a,d))) := by
      apply mult_congr
      intro a ha
      rw [← Nat.mul_pow,Nat.mul_comm,dummy_slack hc ha hd]
    _ = _ := by rw [mult_power,sum]

theorem energy_split (hc : c=0 ∨ c=1) (k : Nat) :
    energy k c * (2*k)^((ordered k c).length*(2*k)) = realEnergy k c * slackEnergy k c := by
  rw [energy,realEnergy,moment_map,moment_map,pool,mult_append,mult_map,mult_map,
      Nat.mul_assoc,aux_energy hc k]

#print axioms energy_split
end QueensUpper
