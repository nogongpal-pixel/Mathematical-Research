import A3.Upper

/-! The left operations insert a letter before a Y prefix. The higher
letter is commuted to the end of that prefix by the derivation D. -/
namespace A3

def takeY (i : Letter) : Module.End ℚ Arr where
  toFun G v y := G v (i::y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def derive (i : Letter) : Module.End ℚ Arr :=
  LinearMap.pi (fun v => (D i).comp (LinearMap.proj v))

noncomputable def step (i : Letter) : Module.End ℚ Arr :=
  if i < 4 then takeY i else pushX i + derive i

theorem step_y (i : Letter) (hi : i < 4) (G : Arr) (v y : Word) :
    step i G v y = G v (i::y) := by rw [step, if_pos hi]; rfl

theorem step_h (i : Letter) (hi : 4 ≤ i) (G : Arr) (v : Word) :
    step i G v = G (i::v) + D i (G v) := by rw [step, if_neg (not_lt.mpr hi)]; rfl

theorem step_ok (k : Letter) (G : Arr) (h : UpperOK G) : UpperOK (step k G) := by
  intro u v y i j hi hj
  by_cases hk : k < 4
  · simp only [step_y k hk]
    exact h u v (k::y) i j hi hj
  · have e : G (u ++ i :: j :: v) - G (u ++ j :: i :: v) =
        fun t => act i j (fun a b => G (u ++ a :: b :: v) t) :=
      funext (fun t => h u v t i j hi hj)
    simp only [step_h k (le_of_not_gt hk), Pi.add_apply]
    rw [add_sub_add_comm, act_add i j (fun a b => G (k::(u ++ a :: b :: v)) y)
        (fun a b => D k (G (u ++ a :: b :: v)) y)]
    refine congrArg₂ (· + ·) (h (k::u) v y i j hi hj) ?_
    change (D k (G (u ++ i :: j :: v)) - D k (G (u ++ j :: i :: v))) y = _
    rw [← map_sub, e]
    exact d_act i j k (fun a b => G (u ++ a :: b :: v)) y

theorem step_ycross (i j : Letter) (hi : 4 ≤ i) (hj : j < 4) (G : Arr) (v y : Word) :
    step j (step i G) v y - step i (step j G) v y =
      act i j (fun a b => step b (step a G) v y) := by
  rw [step_y j hj, step_h i hi, Pi.add_apply, D_cons, if_pos hj,
    step_h i hi, Pi.add_apply, step_y j hj]
  have e : step j G v = fun t => G v (j :: t) := funext (step_y j hj G v)
  rw [e, ← add_assoc, add_sub_cancel_left]
  exact act_congr i j _ _ (fun a b ha hb => by rw [step_y b hb, step_y a ha]) hj

theorem step_both (i j : Letter) (hi : 4 ≤ i) (hj : 4 ≤ j) (G : Arr) (v y : Word) :
    step j (step i G) v y - step i (step j G) v y =
    (G (i :: j :: v) y - G (j :: i :: v) y) +
    (D j (D i (G v)) y - D i (D j (G v)) y) := by
  simp only [step_h i hi, step_h j hj, map_add, Pi.add_apply]
  ring

theorem step_cross (G : Arr) (h : UpperOK G) (v y : Word) :
    Pairs (fun i j => step j (step i G) v y) := by
  intro i j hij
  rcases hij with ⟨hi,hj⟩ | ⟨hi,hj⟩
  · exact step_ycross i j hi hj G v y
  · have hi' : (4 : Letter) ≤ i := le_trans (by decide : (4 : Letter) ≤ 7) hi
    rw [step_both i j hi' hj.1]
    have e := h [] v y i j hi hj
    simp only [List.nil_append] at e
    rw [e, D_comm i j hi hj]
    have hi2 : i = 7 ∨ i = 8 := (by decide : ∀ z : Fin 9, 7 ≤ z → z = 7 ∨ z = 8) i hi
    have hj2 : j = 4 ∨ j = 5 ∨ j = 6 :=
      (by decide : ∀ x : Fin 9, (4 ≤ x ∧ x < 7) → x = 4 ∨ x = 5 ∨ x = 6) j hj
    rcases hi2 with rfl | rfl <;> rcases hj2 with rfl | rfl | rfl <;>
      norm_num [act, br] <;> (symm; apply step_both <;> decide)

noncomputable def readY : Word → Module.End ℚ Arr
  | [] => LinearMap.id
  | i :: u => (readY u).comp (step i)

theorem readY_append (u v : Word) (G : Arr) :
    readY (u ++ v) G = readY v (readY u G) := by
  induction u generalizing G with
  | nil => rfl
  | cons i u ih => exact ih (step i G)

theorem readY_ok (u : Word) (G : Arr) (h : UpperOK G) :
    UpperOK (readY u G) := by
  induction u generalizing G with
  | nil => exact h
  | cons i u ih => exact ih (step i G) (step_ok i G h)

noncomputable def lower (G : Arr) : SeqQ := fun w => readY w G [] []

theorem lower_adj (G : Arr) (h : UpperOK G) : Adj (lower G) := by
  intro u v i j hij
  let L := (atPair [] []).comp (readY v)
  let H := readY u G
  have e : step j (step i H) - step i (step j H) =
      fun w y => act i j (fun a b => step b (step a H) w y) :=
    funext fun w => funext fun y => step_cross H (readY_ok u G h) w y i j hij
  simp only [lower, readY_append]
  change L (step j (step i H)) - L (step i (step j H)) =
    act i j (fun a b => L (step b (step a H)))
  rw [← map_sub, e]
  exact linear_act2 i j L (fun a b => step b (step a H))

end A3
