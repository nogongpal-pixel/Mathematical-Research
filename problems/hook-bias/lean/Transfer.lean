import Counts
import Progression

noncomputable section
open Finset
namespace Hook

variable {p : ℤ → ℝ} {f g : ℕ → ℝ} {c d : ℝ}

lemma Mean.zero : Mean p (fun _ => 0) 0 := ⟨0, by simp⟩

lemma Mean.add (hf : Mean p f c) (hg : Mean p g d) :
    Mean p (fun n => f n + g n) (c+d) := by
  obtain ⟨A,hA⟩ := hf
  obtain ⟨B,hB⟩ := hg
  refine ⟨A+B, fun n => ?_⟩
  rw [add_mul, add_mul, add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add (hA n) (hB n))

lemma Mean.sub (hf : Mean p f c) (hg : Mean p g d) :
    Mean p (fun n => f n - g n) (c-d) := by
  obtain ⟨A,hA⟩ := hf
  obtain ⟨B,hB⟩ := hg
  refine ⟨A+B, fun n => ?_⟩
  rw [sub_mul, add_mul, sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (hA n) (hB n))

lemma Mean.sum {ι : Type} {F : ι → ℕ → ℝ} {C : ι → ℝ} {s : Finset ι}
    (hf : ∀ i ∈ s, Mean p (F i) (C i)) :
    Mean p (fun n => ∑ i ∈ s, F i n) (∑ i ∈ s, C i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Mean.zero]
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (hf i (mem_insert_self ..)).add (ih (fun j hj => hf j (mem_insert_of_mem hj)))

private def rising (h d : ℕ) : ℝ := h.ascFactorial d

private lemma right_prod (h d : ℕ) :
    rising h (d+1) = (h + (d:ℝ)) * rising h d := by
  simp [rising, Nat.ascFactorial_succ]

private lemma left_prod (h d : ℕ) :
    rising h (d+1) = h * rising (h+1) d := by
  simp only [rising, Nat.ascFactorial_succ, ← Nat.cast_mul, Nat.succ_ascFactorial]

private def weight (M h d l : ℕ) : ℝ :=
  if h = 0 ∧ d = 0 then 0 else rising h d / rising (h+l) (d+1) / M

private lemma weight_zero (M d l : ℕ) : weight M 0 d l = 0 := by
  cases d <;> simp [weight, rising, Nat.zero_ascFactorial]

private lemma weight_step (M h d l : ℕ) :
    weight M (h+1) (d+1) l = weight M (h+1) d l -
      weight M (h+1) d (l+1) + weight M h (d+1) (l+1) := by
  let H := h+1+l
  have H1 : h+1+(l+1) = H+1 := by unfold H; omega
  have H2 : h+(l+1) = H := by unfold H; omega
  have e1 : (H:ℝ) ≠ 0 := by unfold H; positivity
  have e2 : (H:ℝ) + ↑(d+1) ≠ 0 := by unfold H; positivity
  simp only [weight, Nat.succ_ne_zero, false_and, and_false, if_false, H1, H2]
  change rising (h+1) (d+1) / rising H (d+2) / M =
    rising (h+1) d / rising H (d+1) / M - rising (h+1) d / rising (H+1) (d+1) / M +
    rising h (d+1) / rising H (d+2) / M
  rw [← mul_div_mul_left (rising (h+1) d) (rising H (d+1)) e2,
      ← mul_div_mul_left (rising (h+1) d) (rising (H+1) (d+1)) e1,
      ← right_prod H (d+1), ← left_prod H (d+1), left_prod h d, right_prod (h+1) d]
  push_cast
  ring

private lemma weight_top (M h d : ℕ) (hh : 0 < h) :
    weight M h d 0 = 1 / (M * ((h:ℝ) + d)) := by
  have e : rising h d ≠ 0 := by
    cases h with
    | zero => omega
    | succ h => unfold rising; exact_mod_cast (Nat.ascFactorial_pos h d).ne'
  simp only [weight, hh.ne', false_and, if_false, add_zero, right_prod]
  have e' := mul_div_mul_right (1:ℝ) ((h:ℝ) + d) e
  rw [one_mul] at e'
  rw [e']
  simp [div_eq_mul_inv, mul_comm]

private lemma block_step (M k j h l b n : ℕ) (js : List ℕ) :
    block p M k (j::js) (h+1) l b n = block p M k js (h+1) l b n -
      block p M k js (h+1) (l+1) (b+j) n +
      block p M k (j::js) h (l+1) (b+j) n := by
  unfold block
  rw [← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have e : (n:ℤ) - ↑(b+l*M*i) - ↑(j+M*i) = (n:ℤ) - ↑(b+j+(l+1)*M*i) := by
    push_cast
    ring
  simp only [List.map_cons, row, e]

private lemma block_mean (hp : valid p) {M : ℕ} (hM : 0 < M) (k : ℕ)
    (js : List ℕ) (h l b : ℕ) :
    Mean p (block p M k js h l b) (weight M h js.length l) := by
  cases h with
  | zero =>
    rw [weight_zero]
    have ee : block p M k js 0 l b = fun _ => 0 := by funext n; simp [block, row]
    rw [ee]
    exact Mean.zero
  | succ h =>
    cases js with
    | nil =>
      have e : block p M k [] (h+1) l b =
          fun n => ∑ i ∈ range (n+1), p ((n:ℤ) - ↑(b+(h+1)*k+(h+1+l)*M*i)) := by
        funext n
        unfold block
        apply sum_congr rfl
        intro i _
        simp only [List.map_nil, row]
        congr 1
        push_cast
        ring
      rw [e]
      simpa [weight, rising, Nat.ascFactorial_succ, div_eq_mul_inv, mul_comm] using
        progression hp (b+(h+1)*k) ((h+1+l)*M) (by positivity)
    | cons j js =>
      rw [List.length_cons, weight_step, funext (fun n => block_step (p:=p) M k j h l b n js)]
      exact ((block_mean hp hM k js (h+1) l b).sub
        (block_mean hp hM k js (h+1) (l+1) (b+j))).add
        (block_mean hp hM k (j::js) h (l+1) (b+j))
termination_by js.length + h
decreasing_by all_goals simp_all

/-- O(p(n)) error for every fixed hook length, with explicit leading coefficient. -/
theorem product_mean (hp : valid p) {M : ℕ} (hM : 0 < M) (S : Finset ℕ) (t : ℕ) :
    Mean p (productHooks p M S t) (coeff M S t) := by
  unfold productHooks coeff
  refine Mean.sum fun a ha => Mean.sum fun s _ => ?_
  have ht : 0 < t-a := Nat.sub_pos_of_lt (mem_range.mp ha)
  have H := block_mean hp hM (start M s a) (short M S s a) (t-a) 0 0
  rw [weight_top _ _ _ ht] at H
  simpa [short] using H

end Hook
