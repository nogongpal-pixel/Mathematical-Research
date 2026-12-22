import Counts

noncomputable section
namespace Hook
open Finset

theorem reduce (M k j : ℕ) (hM : 0 < M) (hj : j ≤ k) :
    (k-j) % M = (k % M + (M-1)*j) % M := by
  have e : k + (M-1)*j = k-j+M*j := by
    rw [Nat.sub_mul, one_mul]
    have : j ≤ M*j := Nat.le_mul_of_pos_left j hM
    omega
  rw [Nat.mod_add_mod, e, Nat.add_mul_mod_self_left]

lemma start_lt (M s a : ℕ) : a < start M s a := by unfold start; omega

lemma residue {M s : ℕ} (hM : 0 < M) (hs : s < M) (a i : ℕ) :
    (start M s a + M*i) % M = s := by
  rw [Nat.add_mul_mod_self_left]
  unfold start
  rw [Nat.add_mod_mod, show a+1+(s+(M-1)*(a+1)) = s+M*(a+1) by
        rw [Nat.sub_mul, one_mul]
        have := Nat.le_mul_of_pos_left (a+1) hM
        omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]

lemma short_map (M : ℕ) (S : Finset ℕ) (s a i : ℕ) :
    (short M S s a).map (· + M*i) =
    (offsets M S s a).map (fun j => start M s a+M*i-(j+1)) := by
  unfold short
  rw [List.map_map]
  refine List.map_congr_left fun j hj => ?_
  have := List.mem_range.mp (List.mem_filter.mp hj).1
  have := start_lt M s a
  simp only [Function.comp_apply]
  omega

lemma sizes {M : ℕ} {S : Finset ℕ} {s : ℕ} (hM : 0 < M) (hs : s < M)
    (a i : ℕ) :
    let k := start M s a + M*i
    let js := (short M S s a).map (· + M*i)
    js.Nodup ∧ ∀ j ∈ js, allowed M S j ∧ j < k := by
  dsimp only
  rw [short_map]
  have ha := start_lt M s a
  constructor
  · refine List.Nodup.map_on ?_ (List.nodup_range.filter _)
    intro j hj l hl e
    have h1 := List.mem_range.mp (List.mem_filter.mp hj).1
    have h2 := List.mem_range.mp (List.mem_filter.mp hl).1
    omega
  · intro j hj
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hj
    have h1 := List.mem_range.mp (List.mem_filter.mp hu).1
    have h2 := of_decide_eq_true (List.mem_filter.mp hu).2
    refine ⟨⟨by omega, ?_⟩, by omega⟩
    rw [reduce M _ _ hM (by omega), residue hM hs]
    exact h2

theorem sum_sizes {M : ℕ} {S : Finset ℕ} (hM : 0 < M) (hS : ∀ s ∈ S, s < M)
    (a n : ℕ) (f : ℕ → ℝ) (hf : ∀ k, f k ≠ 0 → k ≤ n ∧ k % M ∈ S) :
    (∑ s ∈ S, ∑ i ∈ range (n+1), f (start M s a + M*i)) =
    ∑ k ∈ Icc (a+1) n, f k := by
  let I := S ×ˢ range (n+1)
  let K (p : ℕ × ℕ) := start M p.1 a + M*p.2
  have res : ∀ p ∈ I, K p % M = p.1 := fun p hp =>
    residue hM (hS _ (mem_product.mp hp).1) _ _
  have e : (∑ s ∈ S, ∑ i ∈ range (n+1), f (start M s a + M*i)) =
      ∑ p ∈ I, f (K p) := (sum_product S (range (n+1)) (fun p => f (K p))).symm
  rw [e, ← sum_filter_of_ne (p := fun p => K p ≤ n) (fun p _ h => (hf _ h).1),
    ← sum_filter_of_ne (s := Icc (a+1) n) (p := fun k => k % M ∈ S) (fun k _ h => (hf k h).2)]
  refine sum_bij (fun p _ => K p) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    obtain ⟨hp,hle⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(start_lt M p.1 a).trans_le (Nat.le_add_right ..), hle⟩,
      by rw [res p hp]; exact (mem_product.mp hp).1⟩
  · rintro ⟨s,i⟩ h1 ⟨u,j⟩ h2 he
    have se : s = u := (res _ (mem_filter.mp h1).1).symm.trans
      ((congrArg (· % M) he).trans (res _ (mem_filter.mp h2).1))
    subst u
    have : i = j := Nat.mul_left_cancel hM (Nat.add_left_cancel he)
    rw [this]
  · intro k hk
    obtain ⟨hk,hs⟩ := mem_filter.mp hk
    obtain ⟨ha,hk⟩ := mem_Icc.mp hk
    let i := (k-(a+1))/M
    have hi : i < n+1 := by
      have : i ≤ k-(a+1) := Nat.div_le_self _ _
      omega
    have eq : K (k%M,i) = k := by
      dsimp [K, start, i]
      rw [← reduce M _ _ hM ha, Nat.add_assoc, Nat.mod_add_div]
      omega
    exact ⟨(k%M,i), mem_filter.mpr ⟨mem_product.mpr ⟨hs,mem_range.mpr hi⟩, eq.le.trans hk⟩, eq⟩

end Hook
