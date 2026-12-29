import PathBound
import Padding
import Count
import Entropy
import Scale

/-!
# Explicit hypotheses still needed for the sharp comparison

Each estimate is a finite statement in natural numbers. The input to the
lower estimate is a weighted support of successful histories. The upper
estimate takes weights on all ordered padded matchings. Neither estimate
is asserted to have been proved here.
-/
namespace QueensGrowth
open QueensPerm QueensGeometry QueensCompletion QueensPadding QueensAMGM

def copies (k : Nat) := fact (2*k) * fact (3*k)
def target (k : Nat) (c : Int) (m : Nat) := Q (orderNat k c) ^ (2*m)

theorem copies_pos (k : Nat) : 0 < copies k := Nat.mul_pos (fact_pos _) (fact_pos _)

theorem ordered_count (k : Nat) {c : Int} (hc : c = 0 ∨ c = 1) :
    (ordered k c).length = B k c * copies k := by
  rw [length_ordered k hc, Nat.mul_assoc]
  rfl

def Successful (k : Nat) (c : Int) (M : List Cell) : Prop :=
  M.length = steps k ∧ Pack k c M ∧ Rich k c M ∧ ∀ e ∈ M, e.1 < e.2

/-- Lower estimate for the conditional entropy on successful histories. -/
def GreedyEstimate (k : Nat) (c : Int) (m : Nat) : Prop :=
  ∃ paths : List (List Cell), paths.Nodup ∧ (∀ M ∈ paths, Successful k c M) ∧
    ∃ weight : List Cell → Nat,
    let w := paths.map weight
    (∀ z ∈ w, 0 < z) ∧ 0 < w.sum ∧
    (target k c m * fact (steps k) ^ (8*m)) ^ w.sum * moment w ^ (8*m) ≤
    (2^k * (2^k)^(8*m)) ^ w.sum * (w.sum ^ w.sum) ^ (8*m)

/-- Upper estimate for a given reference law on ordered padded matchings. -/
def ExposureEstimate (k : Nat) (c : Int) (m : Nat) (weight : List AugEdge → Nat) : Prop :=
  let w := (ordered k c).map weight
  (∀ z ∈ w, 0 < z) ∧
  ((2^k)^(8*m)) ^ w.length * (w.sum ^ w.length) ^ (8*m) ≤
  (2^k * target k c m * copies k ^ (8*m)) ^ w.length * prod w ^ (8*m)

variable {k m : Nat} {c : Int}

theorem lower_finite (hc : c = 0 ∨ c = 1) (h : GreedyEstimate k c m) :
    target k c m ≤ 2^k * (A k c * script k)^(8*m) := by
  obtain ⟨paths,nd,ok,weight,pos,mass,est⟩ := h
  have hb := path_bound hc (step_sum k) nd ok
  change paths.length ≤ B k c * script k * fact (steps k) at hb
  have h1 := entropy_to_support pos mass est
  rw [List.length_map] at h1
  have h2 := Nat.le_trans h1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _))
  apply Nat.le_of_mul_le_mul_right (c := fact (steps k)^(8*m)) _ (Nat.pow_pos (fact_pos _))
  refine Nat.le_trans h2 (Nat.le_of_eq ?_)
  rw [factor, Nat.mul_pow (B k c * script k), Nat.mul_pow (2^k * B k c),
    Nat.mul_pow (2^k), Nat.mul_pow (B k c)]
  ac_rfl

theorem upper_finite (hc : c = 0 ∨ c = 1) (hk : 4 ≤ k)
    {weight : List AugEdge → Nat} (h : ExposureEstimate k c m weight) :
    A k c ^ (8*m) ≤ 2^k * target k c m := by
  have size : 0 < ((ordered k c).map weight).length := by
    rw [List.length_map, ordered_count k hc]
    exact Nat.mul_pos (positive hc hk) (copies_pos k)
  have h1 := cross_to_support h.1 size h.2
  rw [List.length_map, ordered_count k hc, Nat.mul_pow (B k c),
    ← Nat.mul_assoc, ← Nat.mul_pow, ← factor] at h1
  exact Nat.le_of_mul_le_mul_right h1 (Nat.pow_pos (copies_pos k))

theorem compare_finite (hc : c = 0 ∨ c = 1) (hk : 4 ≤ k) (hm : 2^(48*m) ≤ k)
    (lo : GreedyEstimate k c m)
    {weight : List AugEdge → Nat} (hi : ExposureEstimate k c m weight) :
    (A k c ^ 4)^m ≤ 2^k * Q (orderNat k c)^m ∧
    Q (orderNat k c)^m ≤ 2^k * (A k c ^ 4)^m := by
  have h₁ : ((A k c ^ 4)^m)^2 = A k c ^ (8*m) := by
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm m 2, ← Nat.mul_assoc]
  have h₂ : (Q (orderNat k c)^m)^2 = target k c m := by
    rw [← Nat.pow_mul, Nat.mul_comm m 2]
    rfl
  constructor
  · apply le_pow_cancel (d := 2) (by decide)
    rw [h₁, Nat.mul_pow, h₂]
    exact Nat.le_trans (upper_finite hc hk hi)
      (Nat.mul_le_mul_right _ (by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))))
  · apply le_pow_cancel (d := 2) (by decide)
    rw [h₂, Nat.mul_pow, h₁]
    refine Nat.le_trans (lower_finite hc lo) ?_
    rw [Nat.mul_pow, Nat.pow_two, Nat.mul_assoc, Nat.mul_comm (A k c ^ (8*m))]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (script_small hm))

def Eventually (P : Nat → Prop) : Prop := ∃ N, ∀ k ≥ N, P k

def LowerInput (c : Int) : Prop :=
  ∀ m, 0 < m → Eventually (fun k => GreedyEstimate k c m)

def UpperInput (c : Int) (reference : Nat → List AugEdge → Nat) : Prop :=
  ∀ m, 0 < m → Eventually (fun k => ExposureEstimate k c m (reference k))

/-- Conditional reduction only. The two inputs cover the main analytic work. -/
theorem sharp_of_estimates (hc : c = 0 ∨ c = 1)
    {reference : Nat → List AugEdge → Nat} (lo : LowerInput c)
    (hi : UpperInput c reference) :
    SameRate (fun k => A k c ^ 4) (fun k => Q (orderNat k c)) ∧
    SameRate (fun k => (2^k * (A k c / 2^k)) ^ 4) (fun k => Q (orderNat k c)) := by
  have h : SameRate (fun k => A k c ^ 4) (fun k => Q (orderNat k c)) := by
    intro m hm
    obtain ⟨L,hL⟩ := lo m hm
    obtain ⟨U,hU⟩ := hi m hm
    refine ⟨L + U + 4 + 2^(48*m), ?_⟩
    intro k hk
    have hpow : 0 ≤ 2^(48*m) := Nat.zero_le _
    exact compare_finite hc (by omega) (by omega) (hL k (by omega)) (hU k (by omega))
  refine ⟨h, ?_⟩
  simp only [exact_scaled, ← factor]
  exact h

#print axioms lower_finite
#print axioms upper_finite
#print axioms sharp_of_estimates
end QueensGrowth
