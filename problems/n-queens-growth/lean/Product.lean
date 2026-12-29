import ExposureBound
import SmallMass

namespace QueensUpper
open QueensChain QueensMass QueensPadding QueensShift QueensAMGM
variable {α β : Type}

theorem swap_product (xs : List α) (ys : List β) (f : α → β → Nat) :
    mult xs (fun x => mult ys (f x)) = mult ys (fun y => mult xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [mult_const]
  | cons x xs ih => simp only [mult_cons, ih, mult_mul]

theorem power_product (xs : List α) (f : α → Nat) (b : Nat) :
    mult xs (fun x => f x ^ b) = mult xs f ^ b := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih, Nat.mul_pow]

theorem by_positions [Inhabited α] (x : List α) (K : Nat) (h : x.length = K)
    (q : α → Nat) : mult (List.range K) (fun i => q (nextAt i x)) = mult x q := by
  subst K
  induction x with
  | nil => rfl
  | cons a xs ih =>
    rw [List.length_cons, List.range_succ_eq_map, mult_cons, mult_cons, ← ih]
    unfold mult
    rw [List.map_map]
    rfl

theorem letter_power [DecidableEq α] (S : List α) (nd : S.Nodup)
    (q : α → Nat) {x : α} (hx : x ∈ S) :
    mult S (fun e => (q e) ^ indicator x e) = q x := by
  have h : mult S (fun e => (q e) ^ indicator x e) =
      mult S (fun e => (q x) ^ indicator e x) := by
    apply mult_congr
    intro e _
    by_cases he : x = e
    · subst e; rfl
    · simp [indicator, he, Ne.symm he]
  rw [h, mult_power, unique_hit nd hx, Nat.pow_one]

theorem letter_product [DecidableEq α] (S : List α) (nd : S.Nodup)
    (q : α → Nat) (X : List α) (sup : ∀ x ∈ X, x ∈ S) :
    mult X q = mult S (fun e => q e ^ hits X e) := by
  calc
    _ = mult X (fun x => mult S (fun e => q e ^ indicator x e)) :=
      mult_congr fun x hx => (letter_power S nd q (sup x hx)).symm
    _ = mult S (fun e => mult X (fun x => q e ^ indicator x e)) :=
      swap_product X S (fun x e => q e ^ indicator x e)
    _ = _ := mult_congr fun e _ => mult_power X (q e) _

theorem marginal_product [DecidableEq α] [Inhabited α] (S : List α) (nd : S.Nodup)
    (paths : List (List α)) (K : Nat) (sup : ∀ X ∈ paths, ∀ x ∈ X, x ∈ S)
    (len : ∀ X ∈ paths, X.length = K) (q : α → Nat) :
    mult (List.range K) (fun i => chosen paths i q) =
    mult S (fun e => q e ^ frequency paths e) := by
  calc
    _ = mult paths (fun X => mult (List.range K) (fun i => q (nextAt i X))) :=
      swap_product _ _ (fun i X => q (nextAt i X))
    _ = mult paths (fun X => mult X q) := mult_congr fun X hx => by_positions X K (len X hx) q
    _ = mult paths (fun X => mult S (fun e => q e ^ hits X e)) :=
      mult_congr fun X hx => letter_product S nd q X (sup X hx)
    _ = mult S (fun e => mult paths (fun X => q e ^ hits X e)) :=
      swap_product paths S (fun X e => q e ^ hits X e)
    _ = _ := mult_congr fun e _ => mult_power paths (q e) _

def energy (k : Nat) (c : Int) :=
  QueensGrowth.moment ((pool k).map (marginal k c))

variable {k d D : Nat} {c : Int}

theorem product_energy (hc : c=0 ∨ c=1) (k : Nat) :
    mult (List.range (3*k)) (fun i => chosen (ordered k c) i (marginal k c)) = energy k c := by
  rw [marginal_product (pool k) (nd_pool k) _ _ (pool_sup hc)
    (fun _ hx => (ordered_properties hc hx).2)]
  unfold energy QueensGrowth.moment
  rw [List.map_map]
  rfl

theorem threshold_pos (hd : 0 < d) : 0 < threshold d :=
  Nat.pow_pos (Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (Nat.succ_pos _)))

theorem marginal_bound (hc : c=0 ∨ c=1) (hd : 0 < d) (hk : scale d ≤ k)
    (hk' : 1 < k) (lo : k^k ≤ D^k * QueensGrowth.B k c)
    (large : (massBase D)^threshold d ≤ k) :
    let N := (ordered k c).length
    (N^d)^N * score k c (marginal k c) ^ d ≤
      (2^k * baseline k (N*(3*k)) ^ d)^N := by
  have a := weighted_bound hc hd hk (marginal k c) (nd_pool k)
    (fun _ he => mem_pool.mp he) (pool_sup hc)
    (small_mass hc hk' (threshold_pos hd) lo large)
  rw [total_marginal hc (nd_pool k) (pool_sup hc)] at a
  apply a
  refine Nat.le_trans (Nat.div_mul_le_self _ _) ?_
  rw [Nat.mul_comm k]
  exact Nat.mul_le_mul_left _ (by omega)

#print axioms marginal_bound
end QueensUpper
