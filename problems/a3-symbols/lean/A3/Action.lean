import A3.Linear
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Field.Rat

namespace A3

private abbrev Wd := List Letter
private abbrev Coeff := Wd → ℚ

private noncomputable def dAux (i : Letter) : Wd → Coeff → ℚ
  | [], _ => 0
  | y :: ys, F =>
    dAux i ys (fun t => F (y :: t)) +
    if y < 4 then act i y (fun j k => F (j :: k :: ys)) else 0

/- The part of D hitting the first letter. -/
private def C (i y : Letter) (F : Coeff) (w : Wd) : ℚ :=
  if y < 4 then act i y (fun j k => F (j :: k :: w)) else 0

private theorem c_add (i y : Letter) (F G : Coeff) (w : Wd) :
    C i y (F + G) w = C i y F w + C i y G w := by
  by_cases h : y < 4 <;> simp [C, h, act_add]

private theorem c_smul (i y : Letter) (m : ℚ) (F : Coeff) (w : Wd) :
    C i y (m • F) w = m * C i y F w := by
  by_cases h : y < 4 <;> simp [C, h, smul_eq_mul, act_smul]

private theorem dAux_add (i : Letter) : ∀ (w : Wd) (F G : Coeff),
    dAux i w (F + G) = dAux i w F + dAux i w G
  | [], _, _ => (zero_add _).symm
  | y :: w, F, G =>
    (congrArg₂ (· + ·) (dAux_add i w (fun t => F (y :: t)) (fun t => G (y :: t)))
      (c_add i y F G w)).trans (add_add_add_comm _ _ _ _)

private theorem dAux_smul (i : Letter) : ∀ (w : Wd) (m : ℚ) (F : Coeff),
    dAux i w (m • F) = m * dAux i w F
  | [], _, _ => (mul_zero _).symm
  | y :: w, m, F =>
    (congrArg₂ (· + ·) (dAux_smul i w m (fun t => F (y :: t)))
      (c_smul i y m F w)).trans (mul_add _ _ _).symm

/-- Transpose of the derivation acting on the free block of Y words. -/
noncomputable def D (i : Letter) : Module.End ℚ (List Letter → ℚ) where
  toFun F w := dAux i w F
  map_add' F G := funext (fun w => dAux_add i w F G)
  map_smul' m F := funext (fun w => dAux_smul i w m F)

theorem D_nil (i : Letter) (F : List Letter → ℚ) : D i F [] = 0 := rfl

theorem D_cons (i : Letter) (F : List Letter → ℚ) (y : Letter) (ys : List Letter) :
    D i F (y :: ys) = D i (fun t => F (y :: t)) ys +
      (if y < 4 then act i y (fun j k => F (j :: k :: ys)) else 0) := rfl

private theorem d_map_act (i y j : Letter) (G : Letter → Letter → Coeff) (w : Wd) :
    D j (fun t => act i y (fun a b => G a b t)) w =
      act i y (fun a b => D j (G a b) w) := by
  unfold act
  split <;> first | exact congrFun (map_zero (D j)) w | simp only [br, ← Pi.sub_def, map_sub, Pi.sub_apply]

/- Both derivations hit the initial letter, first i then j on its two-letter image. -/
private noncomputable def dc (i j y : Letter) (F : Coeff) (w : Wd) : ℚ :=
  if y < 4 then act i y (fun a b =>
    C j b (fun t => F (a :: t)) w + C j a F (b :: w)) else 0

private theorem D_pair (j a b : Letter) (F : Coeff) (w : Wd) :
    D j F (a :: b :: w) = D j (fun t => F (a :: b :: t)) w +
      (C j b (fun t => F (a :: t)) w + C j a F (b :: w)) :=
  add_assoc (D j (fun t => F (a :: b :: t)) w)
    (C j b (fun t => F (a :: t)) w) (C j a F (b :: w))

private theorem C_D (i j y : Letter) (F : Coeff) (w : Wd) :
    C i y (D j F) w = D j (C i y F) w + dc i j y F w := by
  unfold C
  by_cases h : y < 4 <;> simp only [dc, h, D_pair, act_add, ↓reduceIte]
  · exact congrArg (· + _) (d_map_act i y j (fun a b t => F (a :: b :: t)) w).symm
  · exact ((add_zero _).trans (congrFun (map_zero (D j)) w)).symm

/- Contributions where exactly one of the derivations hits the initial letter. -/
private noncomputable def mixed (i j y : Letter) (F : Coeff) (w : Wd) :=
  D j (C i y F) w + D i (C j y F) w

private theorem D2_cons (i j y : Letter) (F : Coeff) (w : Wd) :
    D j (D i F) (y :: w) = D j (D i (fun t => F (y :: t))) w +
      (mixed i j y F w + dc j i y F w) := by
  change D j (D i (fun t => F (y :: t)) + C i y F) w + C j y (D i F) w = _
  simp only [map_add, Pi.add_apply, C_D, mixed, add_assoc]

private theorem mixed_symm (i j y : Letter) (F : Coeff) (w : Wd) :
    mixed j i y F w = mixed i j y F w := add_comm _ _

private theorem act_symm (i j : Letter) (x : Mat) (h : ∀ a b, x a b = x b a) :
    act i j x = 0 := by
  have e : ∀ a b, br x a b = 0 := fun a b => sub_eq_zero.mpr (h a b)
  unfold act
  split <;> simp [e]

/- On each of the four generators the commutator reduces to a cubic identity. -/
set_option maxHeartbeats 3000000 in
private theorem dc_cross (i j : Letter) (hi : 7 ≤ i) (hj : 4 ≤ j ∧ j < 7)
    (y : Letter) (F : Coeff) (w : Wd) :
    dc j i y F w - dc i j y F w = act i j (fun l m => dc m l y F w) := by
  by_cases h : y < 4
  · have small : ∀ i j y : Letter, 7 ≤ i → (4 ≤ j ∧ j < 7) → y < 4 →
        (i = 7 ∨ i = 8) ∧ (j = 4 ∨ j = 5 ∨ j = 6) ∧
        (y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3) := by decide
    obtain ⟨rfl|rfl, rfl|rfl|rfl, rfl|rfl|rfl|rfl⟩ :
        (i = 7 ∨ i = 8) ∧ (j = 4 ∨ j = 5 ∨ j = 6) ∧
        (y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3) := small i j y hi hj h
    all_goals simp [dc, act, C, br, h, show (0 : Letter) < 4 by decide,
      show (1 : Letter) < 4 by decide, show (2 : Letter) < 4 by decide,
      show (3 : Letter) < 4 by decide] <;> ring
  · simp only [dc, if_neg h, sub_self, act_zero]

/-- The derivations obey all six relations of the two older blocks. -/
theorem D_comm (i j : Letter) (hi : 7 ≤ i) (hj : 4 ≤ j ∧ j < 7)
    (F : List Letter → ℚ) (w : List Letter) :
    D j (D i F) w - D i (D j F) w = act i j (fun l m => D m (D l F) w) := by
  induction w generalizing F with
  | nil => simp only [D_nil, sub_self, act_zero]
  | cons y w ih =>
    simp only [D2_cons, act_add,
      act_symm i j (fun l m => mixed l m y F w) (fun l m => mixed_symm m l y F w), zero_add]
    rw [mixed_symm i j, add_sub_add_comm, ih, add_sub_add_left_eq_sub, dc_cross i j hi hj]

end A3
