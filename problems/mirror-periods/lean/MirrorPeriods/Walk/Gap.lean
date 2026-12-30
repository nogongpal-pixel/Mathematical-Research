module

public import MirrorPeriods.Walk.Vertices

/-!
# Gaps between vertices

On either layer a nonzero horizontal coordinate difference has magnitude
between B and T. A ratio greater than one forces both chords to be horizontal.
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Walk

variable {n : ℕ}

def Level (b : Bits n) (r : ℝ) : Prop :=
  r = 0 ∨ r = (A b : ℝ) ∨ r = -(B b : ℝ)

theorem corner_level (b : Bits n) {j k : Fin 3} (hjk : j ≠ k)
    {i : Fin 3} (hi : i ≠ 2) : Level b (corner b j k i) := by
  have he := coord_corner b i j k
  simp only [coord, hi, ite_false, LinearMap.proj_apply] at he
  grind [Level]

theorem vertex_level (b : Bits n) {p : E} (hp : p ∈ corners b) {i : Fin 3} (hi : i ≠ 2) :
    (p 2 = 1 ∧ Level b (p i)) ∨ (p 2 = -1 ∧ Level b (-p i)) := by
  obtain ⟨j, k, hjk, rfl | rfl⟩ := hp
  all_goals simp [corner_height, corner_level b hjk hi]

theorem level_gap (b : Bits n) {x y : ℝ} (hx : Level b x) (hy : Level b y) (h : x ≠ y) :
    (B b : ℝ) ≤ |x - y| ∧ |x - y| ≤ (T n : ℝ) := by
  have ht : (A b : ℝ) + B b = T n := by exact_mod_cast total b
  have hb : 0 < (B b : ℝ) := by exact_mod_cast B_pos b
  have ha : (B b : ℝ) < A b := by exact_mod_cast B_lt_A b
  rw [le_abs, abs_le]
  grind [Level]

theorem gap (b : Bits n) {p q : E} (hp : p ∈ corners b) (hq : q ∈ corners b)
    (hz : p 2 = q 2) (i : Fin 3) (hi : p i ≠ q i) :
    (B b : ℝ) ≤ |p i - q i| ∧ |p i - q i| ≤ (T n : ℝ) := by
  have h : i ≠ 2 := fun e => hi (e.symm ▸ hz)
  rcases vertex_level b hp h with ⟨zp, lp⟩ | ⟨zp, lp⟩ <;>
    rcases vertex_level b hq h with ⟨zq, lq⟩ | ⟨zq, lq⟩
  case inr.inr => simpa only [neg_sub_neg, abs_sub_comm] using level_gap b lp lq (by simpa using hi)
  case inl.inl => exact level_gap b lp lq hi
  all_goals linarith

theorem horizontal (b : Bits n) {p q u v : E} (hp : p ∈ corners b) (hq : q ∈ corners b)
    (hu : u ∈ corners b) (hv : v ∈ corners b)
    {r : ℝ} (hr : 1 < r) (h : p - q = r • (u - v)) :
    p 2 = q 2 ∧ u 2 = v 2 := by
  have hz {x : E} (hx : x ∈ corners b) : x 2 = 1 ∨ x 2 = -1 :=
    (vertex_level b hx (i := 0) (by decide)).imp And.left And.left
  have he : p 2 - q 2 = r * (u 2 - v 2) := congrFun h 2
  rcases hz hu with h₁ | h₁ <;> rcases hz hv with h₂ | h₂
  all_goals rw [h₁, h₂] at he
  all_goals grind

def Ratios (K : Set E) : Set ℝ :=
  {r | ∃ p ∈ K.extremePoints ℝ, ∃ q ∈ K.extremePoints ℝ,
       ∃ u ∈ K.extremePoints ℝ, ∃ v ∈ K.extremePoints ℝ, u ≠ v ∧ p - q = r • (u - v)}

theorem ratio_bound (b : Bits n) {r : ℝ} (hr : 1 < r) (h : r ∈ Ratios (newton (law b))) :
    r * (B b : ℝ) ≤ T n := by
  simp only [Ratios, vertices, Set.mem_ofPred_eq] at h
  obtain ⟨p, hp, q, hq, u, hu, v, hv, hne, he⟩ := h
  obtain ⟨hpq, huv⟩ := horizontal b hp hq hu hv hr he
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have e : p i - q i = r * (u i - v i) := congrFun he i
  have hr' : 0 < r := zero_lt_one.trans hr
  have hi' : p i ≠ q i := sub_ne_zero.mp (e.symm ▸ mul_ne_zero hr'.ne' (sub_ne_zero.mpr hi))
  refine (mul_le_mul_of_nonneg_left (gap b hu hv huv i hi).1 hr'.le).trans ?_
  simpa only [e, abs_mul, abs_of_pos hr'] using (gap b hp hq hpq i hi').2

end MirrorPeriods.Walk
