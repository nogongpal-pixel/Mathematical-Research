import Represent
import Permutations

/-! Exposing the first i entries of a uniformly permuted list misses
a prescribed set of at least d blockers with probability at most
((N-i)/N)^d. The result is stated with integer cross-multiplication. -/
namespace QueensExposure
open QueensPerm QueensOrient

variable {α β : Type}

def avoiding (good : α → Bool) (i : Nat) (M : List α) : List (List α) :=
  (permute M).filter (fun s => (s.take i).all good)

theorem mem_avoiding {good : α → Bool} {i : Nat} {M s : List α} :
    s ∈ avoiding good i M ↔ s.Perm M ∧ ∀ x ∈ s.take i, good x = true := by
  simp only [avoiding, List.mem_filter, mem_permute, List.all_eq_true]

theorem weighted_length {f : α → List β} {A B : Nat} {L : List α}
    (h : ∀ x ∈ L, (f x).length * A ≤ B) : (L.flatMap f).length * A ≤ L.length * B := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, Nat.add_mul, List.length_cons,
        Nat.succ_mul, Nat.add_comm _ B]
    exact Nat.add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem x hy))

theorem bernoulli (d n : Nat) : (n+1-d)*(n+1)^d ≤ (n+1)*n^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    by_cases le : n ≤ d
    · rw [Nat.sub_eq_zero_of_le (Nat.succ_le_succ le), Nat.zero_mul]
      exact Nat.zero_le _
    have step : (n+1-(d+1))*(n+1) ≤ (n+1-d)*n := by
      rw [Nat.succ_sub_succ_eq_sub, show n+1-d = n-d+1 by omega, Nat.mul_succ, Nat.succ_mul]
      omega
    rw [Nat.pow_succ, Nat.pow_succ]
    calc
      _ = (n+1-(d+1))*(n+1)*(n+1)^d := by ac_rfl
      _ ≤ (n+1-d)*n*(n+1)^d := Nat.mul_le_mul_right _ step
      _ = (n+1-d)*(n+1)^d*n := by ac_rfl
      _ ≤ (n+1)*n^d*n := Nat.mul_le_mul_right _ ih
      _ = _ := by ac_rfl

private theorem exposure_cover [DecidableEq α] (good : α → Bool) (i : Nat) {M : List α}
    (nd : M.Nodup) (pos : 0 < M.length) :
    (avoiding good (i+1) M).length ≤ ((M.filter good).flatMap fun x =>
      (avoiding good i (M.erase x)).map (List.cons x)).length := by
  refine size_bound ((nd_permute nd).filter _) ?_
  intro s hs
  obtain ⟨perm,all⟩ := mem_avoiding.mp hs
  cases s with
  | nil =>
    have empty := perm.length_eq
    simp at empty
    omega
  | cons x xs =>
    obtain ⟨inx,p⟩ := List.cons_perm_iff_perm_erase.mp perm
    rw [List.take_succ_cons] at all
    refine List.mem_flatMap.mpr ⟨x,List.mem_filter.mpr ⟨inx,all x List.mem_cons_self⟩,
      List.mem_map.mpr ⟨xs,mem_avoiding.mpr ⟨p,?_⟩,rfl⟩⟩
    exact fun y hy => all y (List.mem_cons_of_mem x hy)

theorem exposure_bound {good : α → Bool} {i d : Nat} {M : List α} (nd : M.Nodup)
    (hi : i ≤ M.length) (hb : (M.filter good).length + d ≤ M.length) :
    (avoiding good i M).length * M.length ^ d ≤ fact M.length * (M.length - i)^d := by
  classical
  induction i generalizing M with
  | zero =>
    rw [Nat.sub_zero,← length_permute]
    exact Nat.mul_le_mul_right _ (List.length_filter_le _ _)
  | succ i ih =>
    obtain ⟨n,hn⟩ : ∃ n, M.length = n+1 := ⟨M.length-1,by omega⟩
    have cov := exposure_cover good i nd (by omega)
    by_cases de : d = 0
    · rw [de, Nat.pow_zero, Nat.pow_zero, Nat.mul_one, Nat.mul_one, ← length_permute]
      exact List.length_filter_le _ _
    by_cases empty : M.filter good = []
    · rw [empty, List.flatMap_nil, List.length_nil] at cov
      rw [Nat.eq_zero_of_le_zero cov, Nat.zero_mul]
      exact Nat.zero_le _
    have hnpos : 0 < n := by
      have := List.length_pos_iff.mpr empty
      omega
    have tail : ∀ x ∈ M.filter good,
        ((avoiding good i (M.erase x)).map (List.cons x)).length * n ^ d
          ≤ fact n * (n - i)^d := by
      intro x hx
      have xm := (List.mem_filter.mp hx).1
      have hl : (M.erase x).length = n := by rw [List.length_erase_of_mem xm, hn]; omega
      have hg : ((M.erase x).filter good).length + d ≤ (M.erase x).length := by
        rw [← List.erase_filter,List.length_erase_of_mem hx]
        have := List.length_pos_of_mem hx
        omega
      rw [List.length_map,← hl]
      exact ih (nd.erase x) (by omega) hg
    have main := Nat.le_trans (Nat.mul_le_mul_right (n^d) cov)
      (Nat.le_trans (weighted_length tail)
        (Nat.mul_le_mul_right _ (show (M.filter good).length ≤ n+1-d by omega)))
    rw [hn, fact, Nat.succ_sub_succ_eq_sub]
    apply Nat.le_of_mul_le_mul_right (c := n^d) _ (Nat.pow_pos hnpos)
    calc
      _ = ((avoiding good (i+1) M).length * n^d) * (n+1)^d := by ac_rfl
      _ ≤ ((n+1-d) * (fact n * (n-i)^d)) * (n+1)^d := Nat.mul_le_mul_right _ main
      _ = ((n+1-d) * (n+1)^d) * (fact n * (n-i)^d) := by ac_rfl
      _ ≤ ((n+1)*n^d) * (fact n * (n-i)^d) := Nat.mul_le_mul_right _ (bernoulli d n)
      _ = _ := by ac_rfl

#print axioms exposure_bound
end QueensExposure
