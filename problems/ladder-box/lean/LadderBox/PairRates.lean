import LadderBox.RateMoments
import LadderBox.PairWeights

/-! # Averaging the ordered sector polynomials of Section 6 -/

noncomputable section
namespace LadderBox.Rates
set_option maxHeartbeats 1000000

theorem mean_F₁ {n : ℕ} (hn : 0 < n) :
    mean n (F₁ n) = J n := by
  let N := (n : ℝ)
  refine (mean_formula hn (F₁ n) (N*(N - 2)/4) (-(N - 1)/2) (1/4) 0 (1/4) 0 (N*(N - 2)/4) (1/4) 0 0
    ?_ ?_ ?_).trans ?_
  all_goals try unfold N
  · intro h s; unfold sym F₁; ring
  · intro s; unfold sym F₁; ring
  · intro s; unfold sym F₁; ring
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hd : 2 * (n : ℝ) - 1 ≠ 0 := by linarith [show 1 ≤ (n : ℝ) by exact_mod_cast hn]
    have hp : (n : ℝ) + 1 ≠ 0 := by positivity
    unfold J P U
    have hd₂ : (n:ℝ)*2 - 1 ≠ 0 := by rw [mul_comm]; exact hd
    field_simp [hd₂]
    ring

theorem mean_F₂ {n : ℕ} (hn : 0 < n) :
    mean n (F₂ n) = 2 * P n := by
  let N := (n : ℝ)
  refine (mean_formula hn (F₂ n) 0 0 0 0 0 0 0 0 ((N - 1)*(N + 1)/4) (1/4)
    ?_ ?_ ?_).trans ?_
  all_goals try unfold N
  · intro h s; unfold sym F₂; ring
  · intro s; unfold sym F₂; ring
  · intro s; unfold sym F₂; ring
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hd : 2 * (n : ℝ) - 1 ≠ 0 := by linarith [show 1 ≤ (n : ℝ) by exact_mod_cast hn]
    have hp : (n : ℝ) + 1 ≠ 0 := by positivity
    unfold P U
    have hd₂ : (n:ℝ)*2 - 1 ≠ 0 := by rw [mul_comm]; exact hd
    field_simp [hd₂]
    ring

theorem mean_F₃ {n : ℕ} (hn : 0 < n) :
    mean n (F₃ n) = D n := by
  let N := (n : ℝ)
  refine (mean_formula hn (F₃ n) 0 0 0 0 0 0 (N^2/4) (1/4) 0 0
    ?_ ?_ ?_).trans ?_
  all_goals try unfold N
  · intro h s; unfold sym F₃; ring
  · intro s; unfold sym F₃; ring
  · intro s; unfold sym F₃; ring
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hd : 2 * (n : ℝ) - 1 ≠ 0 := by linarith [show 1 ≤ (n : ℝ) by exact_mod_cast hn]
    have hp : (n : ℝ) + 1 ≠ 0 := by positivity
    unfold D U
    have hd₂ : (n:ℝ)*2 - 1 ≠ 0 := by rw [mul_comm]; exact hd
    field_simp [hd₂]
    ring

theorem mean_F₄ {n : ℕ} (hn : 0 < n) :
    mean n (F₄ n) = J n := by
  let N := (n : ℝ)
  refine (mean_formula hn (F₄ n) (N^2/4) 0 (-1/4) 0 (-1/4) 0 (-N^2/4) (1/4) 0 0
    ?_ ?_ ?_).trans ?_
  all_goals try unfold N
  · intro h s; unfold sym F₄; ring
  · intro s; unfold sym F₄; ring
  · intro s; unfold sym F₄; ring
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hd : 2 * (n : ℝ) - 1 ≠ 0 := by linarith [show 1 ≤ (n : ℝ) by exact_mod_cast hn]
    have hp : (n : ℝ) + 1 ≠ 0 := by positivity
    unfold J P U
    have hd₂ : (n:ℝ)*2 - 1 ≠ 0 := by rw [mul_comm]; exact hd
    field_simp [hd₂]
    ring

theorem mean_F₅ {n : ℕ} (hn : 0 < n) :
    mean n (F₅ n) = 2 * D n := by
  let N := (n : ℝ)
  refine (mean_formula hn (F₅ n) 0 0 0 0 0 0 0 0 ((N + 1)^2/4) (-1/4)
    ?_ ?_ ?_).trans ?_
  all_goals try unfold N
  · intro h s; unfold sym F₅; ring
  · intro s; unfold sym F₅; ring
  · intro s; unfold sym F₅; ring
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hd : 2 * (n : ℝ) - 1 ≠ 0 := by linarith [show 1 ≤ (n : ℝ) by exact_mod_cast hn]
    have hp : (n : ℝ) + 1 ≠ 0 := by positivity
    unfold D U
    have hd₂ : (n:ℝ)*2 - 1 ≠ 0 := by rw [mul_comm]; exact hd
    field_simp [hd₂]
    ring

theorem mean_F₆ {n : ℕ} (hn : 0 < n) :
    mean n (F₆ n) = J n := by
  let N := (n : ℝ)
  refine (mean_formula hn (F₆ n) (N*(N - 2)/4) ((N - 1)/2) (1/4) 0 (1/4) 0 (-N*(N - 2)/4) (-1/4) (-(N - 1)*(N + 1)/4) (-1/4)
    ?_ ?_ ?_).trans ?_
  all_goals try unfold N
  · intro h s; unfold sym F₆; ring
  · intro s; unfold sym F₆; ring
  · intro s; unfold sym F₆; ring
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hd : 2 * (n : ℝ) - 1 ≠ 0 := by linarith [show 1 ≤ (n : ℝ) by exact_mod_cast hn]
    have hp : (n : ℝ) + 1 ≠ 0 := by positivity
    unfold J P U
    have hd₂ : (n:ℝ)*2 - 1 ≠ 0 := by rw [mul_comm]; exact hd
    field_simp [hd₂]
    ring

theorem mean_F₇ {n : ℕ} (hn : 0 < n) :
    mean n (F₇ n) = (3 * (n : ℝ)^3 + 13 * n^2 - 4) * U n / (3 * n) - n * (n+1)/2 := by
  let N := (n : ℝ)
  refine (mean_formula hn (F₇ n) (-N^2/2) ((3*N^2 + 8)/12) (-1/2) (1/12) (-1/2) (1/4) (N^2/2) (1/2) ((N - 1)*(N + 1)/4) (1/4)
    ?_ ?_ ?_).trans ?_
  all_goals try unfold N
  · intro h s; unfold sym F₇ productPrefix; ring
  · intro s; unfold sym F₇ productPrefix; ring
  · intro s; unfold sym F₇ productPrefix; ring
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hd : 2 * (n : ℝ) - 1 ≠ 0 := by linarith [show 1 ≤ (n : ℝ) by exact_mod_cast hn]
    have hp : (n : ℝ) + 1 ≠ 0 := by positivity
    unfold U
    have hd₂ : (n:ℝ)*2 - 1 ≠ 0 := by rw [mul_comm]; exact hd
    field_simp [hd₂]
    ring

theorem mean_F₈ {n : ℕ} (hn : 0 < n) :
    mean n (F₈ n) = (n : ℝ) * (n - 1) / 2 := by
  let N := (n : ℝ)
  refine (mean_formula hn (F₈ n) (N*(N - 2)/2) 0 (1/2) 0 (1/2) 0 0 0 0 0
    ?_ ?_ ?_).trans ?_
  all_goals try unfold N
  · intro h s; unfold sym F₈; ring
  · intro s; unfold sym F₈; ring
  · intro s; unfold sym F₈; ring
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hd : 2 * (n : ℝ) - 1 ≠ 0 := by linarith [show 1 ≤ (n : ℝ) by exact_mod_cast hn]
    have hp : (n : ℝ) + 1 ≠ 0 := by positivity
    have hd₂ : (n:ℝ)*2 - 1 ≠ 0 := by rw [mul_comm]; exact hd
    field_simp [hd₂]
    ring

theorem mean_F₉ {n : ℕ} (hn : 0 < n) :
    mean n (F₉ n) = (n : ℝ) * (n + 1)/4 - (3 * n - 1) * U n := by
  let N := (n : ℝ)
  refine (mean_formula hn (F₉ n) (N*(N + 2)/4) (1/2) (-1/4) 0 (-1/4) 0 (-N*(N + 2)/4) (1/4) (-(N + 1)^2/4) (1/4)
    ?_ ?_ ?_).trans ?_
  all_goals try unfold N
  · intro h s; unfold sym F₉; ring
  · intro s; unfold sym F₉; ring
  · intro s; unfold sym F₉; ring
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hd : 2 * (n : ℝ) - 1 ≠ 0 := by linarith [show 1 ≤ (n : ℝ) by exact_mod_cast hn]
    have hp : (n : ℝ) + 1 ≠ 0 := by positivity
    unfold U
    have hd₂ : (n:ℝ)*2 - 1 ≠ 0 := by rw [mul_comm]; exact hd
    field_simp [hd₂]
    ring

theorem mean_F₁₀ {n : ℕ} (hn : 0 < n) :
    mean n (F₁₀ n) = D n := by
  let N := (n : ℝ)
  refine (mean_formula hn (F₁₀ n) 0 0 0 0 0 0 (N^2/4) (1/4) 0 0
    ?_ ?_ ?_).trans ?_
  all_goals try unfold N
  · intro h s; unfold sym F₁₀; ring
  · intro s; unfold sym F₁₀; ring
  · intro s; unfold sym F₁₀; ring
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hd : 2 * (n : ℝ) - 1 ≠ 0 := by linarith [show 1 ≤ (n : ℝ) by exact_mod_cast hn]
    have hp : (n : ℝ) + 1 ≠ 0 := by positivity
    unfold D U
    have hd₂ : (n:ℝ)*2 - 1 ≠ 0 := by rw [mul_comm]; exact hd
    field_simp [hd₂]
    ring

theorem mean_F₁₁ {n : ℕ} (hn : 0 < n) :
    mean n (F₁₁ n) = (n : ℝ) * (n + 1)/4 - (3 * n - 1) * U n := by
  let N := (n : ℝ)
  refine (mean_formula hn (F₁₁ n) (N^2/4) (-N/2) (1/4) 0 (1/4) 0 (-N^2/4) (-1/4) 0 0
    ?_ ?_ ?_).trans ?_
  all_goals try unfold N
  · intro h s; unfold sym F₁₁; ring
  · intro s; unfold sym F₁₁; ring
  · intro s; unfold sym F₁₁; ring
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hd : 2 * (n : ℝ) - 1 ≠ 0 := by linarith [show 1 ≤ (n : ℝ) by exact_mod_cast hn]
    have hp : (n : ℝ) + 1 ≠ 0 := by positivity
    unfold U
    have hd₂ : (n:ℝ)*2 - 1 ≠ 0 := by rw [mul_comm]; exact hd
    field_simp [hd₂]
    ring

theorem mean_F₁₂ {n : ℕ} (hn : 0 < n) :
    mean n (F₁₂ n) = (n : ℝ) * (n^2 - 1)/24 - (n - 1) * (3 * n^2 - 2 * n + 1) * U n / (6 * n) := by
  let N := (n : ℝ)
  refine (mean_formula hn (F₁₂ n) (N*(N - 2)*(N - 1)/24) (-(3*N^2 - 6*N + 2)/24) ((N - 1)/8) (-1/24) ((N - 1)/8) (-1/8) 0 0 0 0
    ?_ ?_ ?_).trans ?_
  all_goals try unfold N
  · intro h s; unfold sym F₁₂ squarePrefix; ring
  · intro s; unfold sym F₁₂ squarePrefix; ring
  · intro s; unfold sym F₁₂ squarePrefix; ring
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hd : 2 * (n : ℝ) - 1 ≠ 0 := by linarith [show 1 ≤ (n : ℝ) by exact_mod_cast hn]
    have hp : (n : ℝ) + 1 ≠ 0 := by positivity
    unfold U
    have hd₂ : (n:ℝ)*2 - 1 ≠ 0 := by rw [mul_comm]; exact hd
    field_simp [hd₂]
    ring
end LadderBox.Rates
end
