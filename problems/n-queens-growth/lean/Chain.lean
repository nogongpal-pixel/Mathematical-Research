import Fibres

/-!
# Finite uniform chain rule with arbitrary local reference weights

For N distinct histories of length K, let Zᵢ bound the mean total weight
available at step i. Then Nᴺ times the product of all chosen weights is
at most (∏ Zᵢ)ᴺ. All divisions used in the proof are exact after scaling.
-/
namespace QueensChain
open QueensGrowth QueensAMGM
variable {α : Type} [DecidableEq α] [Inhabited α]
variable {paths : List (List α)} {i : Nat}

def chosen (paths : List (List α)) (i : Nat) (q : α → Nat) :=
  mult paths (fun x => q (nextAt i x))

theorem one_step (len : ∀ x ∈ paths, i < x.length)
    (q : α → Nat) (choices : List α → List α)
    (ok : ∀ x ∈ paths, nextAt i x ∈ choices (x.take i))
    (Z : Nat) (bound : norm paths i q choices ≤ paths.length * Z) :
    mult paths (fibre paths i) * chosen paths i q ≤
    Z ^ paths.length * mult paths (fibre paths (i+1)) := by
  let N := paths.length
  let D := mult paths (fibre paths (i+1))
  let W := fun x => fibre paths i x * share paths i D q x
  have pD : 0 < D := mult_pos (fibre_pos _ _)
  have pN : 0 < N^N := by
    cases N with
    | zero => exact Nat.zero_lt_one
    | succ n => exact Nat.pow_pos (Nat.succ_pos _)
  have a := amgm (paths.map W)
  rw [List.length_map] at a
  have b : total paths W ≤ N * Z * D :=
    Nat.le_trans (transport len D q choices ok) (Nat.mul_le_mul_right _ bound)
  have h : mult paths W * N^N ≤ (N*Z*D)^N :=
    Nat.le_trans a (Nat.pow_le_pow_left b _)
  rw [Nat.mul_assoc, Nat.mul_pow, Nat.mul_comm (N^N)] at h
  have h' := Nat.le_of_mul_le_mul_right h pN
  have eq : mult paths W * D = mult paths (fibre paths i) * chosen paths i q * D^N := by
    change mult paths W * mult paths (fibre paths (i+1)) = _
    rw [← mult_mul, show D^N = mult paths (fun _ => D) from (mult_const paths D).symm]
    unfold chosen
    rw [← mult_mul, ← mult_mul]
    apply mult_congr
    intro x hx
    have hd : fibre paths (i+1) x ∣ D := divides_prod (List.mem_map.mpr ⟨x,hx,rfl⟩)
    change fibre paths i x * (q (nextAt i x) * (D / fibre paths (i+1) x)) *
      fibre paths (i+1) x = _
    rw [← Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm (D / _), Nat.mul_div_cancel' hd]
  apply Nat.le_of_mul_le_mul_right (c := D^N) _ (Nat.pow_pos pD)
  rw [← eq]
  refine Nat.le_trans (Nat.mul_le_mul_right D h') ?_
  rw [Nat.mul_pow]
  change Z^N * D^N * D ≤ Z^N * D * D^N
  exact Nat.le_of_eq (Nat.mul_right_comm _ _ _)

def cumulative (paths : List (List α)) (q : Nat → α → Nat) (K : Nat) :=
  mult (List.range K) (fun i => chosen paths i (q i))

omit [DecidableEq α] [Inhabited α] in
theorem mult_succ (f : Nat → Nat) (K : Nat) :
    mult (List.range (K+1)) f = mult (List.range K) f * f K := by
  simp [mult,List.range_succ,prod_append]

theorem iterate (paths : List (List α)) (q : Nat → α → Nat)
    (choices : List α → List α) (Z : Nat → Nat) (t : Nat)
    (len : ∀ x ∈ paths, t ≤ x.length)
    (ok : ∀ x ∈ paths, ∀ i < t, nextAt i x ∈ choices (x.take i))
    (bound : ∀ i < t, norm paths i (q i) choices ≤ paths.length * Z i) :
    paths.length ^ paths.length * cumulative paths q t ≤
    mult (List.range t) Z ^ paths.length * mult paths (fibre paths t) := by
  induction t with
  | zero =>
    have h : fibre paths 0 = fun _ => paths.length := by
      funext x
      simp [fibre,count,indicator,total_const]
    simp [cumulative,h,mult_const]
  | succ t ih =>
    have h := ih (fun x hx => Nat.le_of_succ_le (len x hx))
      (fun x hx i hi => ok x hx i (by omega)) (fun i hi => bound i (by omega))
    have g := one_step (paths := paths) (i := t) (fun x hx => len x hx)
      (q t) choices (fun x hx => ok x hx t (Nat.lt_succ_self _)) (Z t)
      (bound t (Nat.lt_succ_self _))
    unfold cumulative at *
    rw [mult_succ, mult_succ, Nat.mul_pow, ← Nat.mul_assoc, Nat.mul_assoc _ (Z t ^ _)]
    exact Nat.le_trans (Nat.mul_le_mul_right _ h)
      (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ g)

theorem chain (paths : List (List α)) (q : Nat → α → Nat)
    (choices : List α → List α) (Z : Nat → Nat) (K : Nat)
    (nd : paths.Nodup) (len : ∀ x ∈ paths, x.length = K)
    (ok : ∀ x ∈ paths, ∀ i < K, nextAt i x ∈ choices (x.take i))
    (bound : ∀ i < K, norm paths i (q i) choices ≤ paths.length * Z i) :
    paths.length ^ paths.length * cumulative paths q K ≤
    mult (List.range K) Z ^ paths.length := by
  have a := iterate paths q choices Z K (fun x hx => Nat.le_of_eq (len x hx).symm) ok bound
  have h : mult paths (fibre paths K) = mult paths (fun _ => 1) := by
    apply mult_congr
    intro x hx
    unfold fibre count
    rw [List.take_of_length_le (Nat.le_of_eq (len x hx)), ← unique_hit nd hx]
    unfold total
    apply congrArg List.sum
    apply List.map_congr_left
    intro y hy
    rw [List.take_of_length_le (Nat.le_of_eq (len y hy))]
  rw [h, mult_const, Nat.one_pow, Nat.mul_one] at a
  exact a

#print axioms chain
end QueensChain
