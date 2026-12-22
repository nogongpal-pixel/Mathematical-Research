import Indexing
import Comb
import Cells
import Transfer

noncomputable section
open Finset
namespace Hook

/-- Actual cells in all admissible partitions, indexed by arm, row size and rank. -/
def congrHooks (M : ℕ) (S : Finset ℕ) (t n : ℕ) : ℝ :=
  ∑ a ∈ range t, ∑ k ∈ Icc (a+1) n, ∑ x ∈ parts M S n, cells k a t x

private lemma omit_zero (f : ℕ → ℕ) (q : ℕ → Bool) (L : List ℕ)
    (h : ∀ j ∈ L, q j = false → f j = 0) :
    ((L.filter q).map f).sum = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons j L ih =>
    have e := ih fun i hi => h i (by simp [hi])
    cases hj : q j with
    | false => simp [hj,e,h j (by simp) hj]
    | true => simp [hj,e]

variable {M s a n i k t : ℕ} {S : Finset ℕ}

theorem short_leg (hM : 0 < M) (hs : s < M) (a i : ℕ)
    {x : Multiset ℕ} (hx : x ∈ parts M S n) :
    leg ((short M S s a).map (· + M*i)) x = below (start M s a + M*i) a x := by
  rw [short_map]
  unfold leg below offsets
  rw [List.map_map]
  apply omit_zero
  intro j hj hq
  have ha := List.mem_range.mp hj
  have := start_lt M s a
  apply Multiset.count_eq_zero.mpr
  intro h
  have hx' := ((mem_parts.mp hx).2 _ h).2
  rw [reduce M _ _ hM (by omega), residue hM hs] at hx'
  simp [hx'] at hq

private lemma at_size (hM : 0 < M) (hs : s < M) (hsS : s ∈ S) (a i t n : ℕ) :
    let k := start M s a + M*i
    row (pCount M S) k ((short M S s a).map (· + M*i)) (t-a) (n:ℤ) =
      ∑ x ∈ parts M S n, cells k a t x := by
  dsimp only
  have hk : allowed M S (start M s a + M*i) :=
    ⟨by have := start_lt M s a; omega, by rw [residue hM hs]; exact hsS⟩
  obtain ⟨hd,hj⟩ := sizes (S:=S) hM hs a i
  rw [row_eq_count hk _ _ _ hd hj, rowCount, ← sum_boole]
  apply sum_congr rfl
  intro x hx
  rw [short_leg hM hs a i hx, cells_eq]

theorem enumeration (hM : 0 < M) (hS : ∀ s ∈ S, s < M) (t : ℕ) :
    productHooks (pCount M S) M S t = congrHooks M S t := by
  funext n
  unfold productHooks congrHooks
  apply sum_congr rfl
  intro a _
  have hf : ∀ k, (∑ x ∈ parts M S n, cells k a t x) ≠ 0 → k ≤ n ∧ k % M ∈ S := by
    intro k h
    by_contra bad
    apply h
    apply sum_eq_zero
    intro x hx
    apply cells_zero
    intro hk
    obtain ⟨hz,hx⟩ := mem_parts.mp hx
    have := Multiset.le_sum_of_mem hk
    exact bad ⟨by omega, (hx _ hk).2⟩
  rw [← sum_sizes hM hS a n _ hf]
  apply sum_congr rfl
  intro s hs
  unfold block
  apply sum_congr rfl
  intro i _
  simp only [zero_mul, add_zero, Nat.cast_zero, sub_zero]
  exact at_size hM (hS _ hs) hs a i t n

/-- No asymptotic input is needed for this estimate. -/
theorem congr_mean (hM : 1 < M) (hS : ∀ s ∈ S, s < M) (hs : 1 ∈ S) (t : ℕ) :
    Mean (pCount M S) (congrHooks M S t) (coeff M S t) := by
  have hp : valid (pCount M S) := pCount_valid ⟨by decide, by rwa [Nat.mod_eq_of_lt hM]⟩
  rw [← enumeration (by omega : 0 < M) hS]
  exact product_mean hp (by omega) _ _

end Hook
