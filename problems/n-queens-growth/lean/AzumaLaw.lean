import Tilt
import Sums

/-! # The exponential moment of a bounded martingale

Weights are nonnegative integers and need not be normalized. Testing
the centered increment against functions of the current sum suffices.
The proof applies also to deterministically weighted increments after
clearing a common denominator. -/

namespace QueensAzuma
open QueensChain
variable {α : Type}
variable {ps : List α} {w : α → Nat} {X : Nat → α → Int} {n B L : Nat}

structure Centered (ps : List α) (w : α → Nat) (X : Nat → α → Int) (n B : Nat) : Prop where
  start : ∀ p ∈ ps, X 0 p = 0
  jump : ∀ i < n, ∀ p ∈ ps, (X (i+1) p - X i p).natAbs ≤ B
  test : ∀ i < n, ∀ f : Int → Nat,
    (ps.map (fun p => ((w p * f (X i p) : Nat) : Int) * (X (i+1) p - X i p))).sum = 0

private theorem neg_sum (ps : List α) (g : α → Int) :
    (ps.map (fun p => -g p)).sum = -(ps.map g).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih => rw [List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons]; omega

theorem Centered.neg (h : Centered ps w X n B) :
    Centered ps w (fun i p => -X i p) n B := by
  constructor
  · intro p hp
    simp [h.start p hp]
  · intro i hi p hp
    rw [show -X (i+1) p - -X i p = -(X (i+1) p - X i p) by omega,Int.natAbs_neg]
    exact h.jump i hi p hp
  · intro i hi f
    have eq (p : α) : -X (i+1) p - -X i p = -(X (i+1) p - X i p) := by omega
    have z := h.test i hi (fun x => f (-x))
    simp only [eq,Int.mul_neg,neg_sum,z,Int.neg_zero]

theorem Centered.distance (h : Centered ps w X n B) {i : Nat} (hi : i ≤ n)
    (p : α) (hp : p ∈ ps) : (X i p).natAbs ≤ i*B := by
  induction i with
  | zero => simp [h.start p hp]
  | succ i ih =>
    have old := ih (by omega)
    have jump := h.jump i hi p hp
    rw [Nat.succ_mul]
    omega

private theorem shifted_sum (ps : List α) (g : α → Nat) (d : α → Int) (L : Nat)
    (pos : ∀ p ∈ ps, 0 ≤ (L:Int) + d p) :
    (total ps (fun p => g p * ((L:Int) + d p).toNat) : Int) =
    ((total ps g * L : Nat) : Int) + (ps.map (fun p => (g p:Int) * d p)).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hp,hs⟩ := List.forall_mem_cons.mp pos
    rw [total_cons,Int.ofNat_add,ih hs,total_cons,List.map_cons,List.sum_cons,
      Nat.add_mul,Int.ofNat_add,Int.ofNat_mul,Int.toNat_of_nonneg hp,Int.mul_add,
      Int.ofNat_mul (g p) L]
    omega

theorem Centered.shift (h : Centered ps w X n B) (hb : B < L)
    {i : Nat} (hi : i < n) (f : Int → Nat) :
    total ps (fun p => w p * f (X i p) * ((L:Int) + (X (i+1) p - X i p)).toNat) =
    total ps (fun p => w p * f (X i p)) * L := by
  apply Int.ofNat_inj.mp
  rw [shifted_sum ps _ (fun p => X (i+1) p - X i p) L (fun p hp => by
    dsimp only; have := h.jump i hi p hp; omega),h.test i hi f,Int.add_zero]

def potential (ps : List α) (w : α → Nat) (X : Nat → α → Int) (B L i : Nat) :=
  total ps (fun p => w p * tilt L (i*B) (X i p))

theorem Centered.initial (h : Centered ps w X n B) (L : Nat) :
    potential ps w X B L 0 = total ps w := by
  refine congrArg List.sum (List.map_congr_left ?_)
  intro p hp
  simp only [h.start p hp,tilt_zero,Nat.zero_mul,Nat.pow_zero,Nat.mul_one]

theorem Centered.step (h : Centered ps w X n B) (hb : B < L)
    {i : Nat} (hi : i < n) :
    potential ps w X B L (i+1) * (L*L-B*B) ≤
      potential ps w X B L i * (L*L * base L ^ B) := by
  let f := tilt L (i*B)
  let u := fun p => w p * f (X i p) * ((L:Int) + (X (i+1) p - X i p)).toNat
  unfold potential
  rw [← total_mul]
  refine Nat.le_trans (show _ ≤ total ps u * (L * base L ^ B) from ?_) ?_
  · rw [← total_mul]
    apply total_le
    intro p hp
    have jump := h.jump i hi p hp
    have eq := tilt_add L (h.distance (Nat.le_of_lt hi) p hp) jump
    rw [show X i p + (X (i+1) p - X i p) = X (i+1) p by omega] at eq
    rw [Nat.succ_mul,eq]
    calc
      _ = w p * f (X i p) * ((L*L-B*B) * tilt L B (X (i+1) p - X i p)) := by
        unfold f; ac_rfl
      _ ≤ w p * f (X i p) * (L * base L^B * ((L:Int) + (X (i+1) p - X i p)).toNat) :=
        Nat.mul_le_mul_left _ (tilt_linear hb jump)
      _ = _ := by unfold u; ac_rfl
  · unfold u
    rw [h.shift hb hi f]
    unfold f
    exact Nat.le_of_eq (by ac_rfl)

theorem Centered.exponential (h : Centered ps w X n B) (hb : B < L)
    {i : Nat} (hi : i ≤ n) :
    potential ps w X B L i * (L*L-B*B)^i ≤
    total ps w * (L*L)^i * base L^(i*B) := by
  induction i with
  | zero => simp [h.initial]
  | succ i ih =>
    rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_right_comm,Nat.pow_succ,Nat.succ_mul,Nat.pow_add]
    refine Nat.le_trans (Nat.mul_le_mul_right _ (h.step hb hi)) ?_
    rw [Nat.mul_right_comm (potential _ _ _ _ _ i)]
    refine Nat.le_trans (Nat.mul_le_mul_right _ (ih (by omega))) ?_
    exact Nat.le_of_eq (by ac_rfl)

#print axioms Centered.exponential
end QueensAzuma
