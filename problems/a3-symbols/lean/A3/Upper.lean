import A3.Ops

/-! Extend the unrestricted X block to the algebra on X,Z.
The first argument of a state is the reversed X prefix. -/
namespace A3

def pushX (j : Letter) : Module.End ℚ Arr where
  toFun F w := F (j :: w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def correction (z x : Letter) (w : Word) : Arr →ₗ[ℚ] SeqQ where
  toFun F t := act z x (fun a b => F (b :: a :: w) t)
  map_add' F G := funext (fun t =>
    act_add z x (fun a b => F (b :: a :: w) t) (fun a b => G (b :: a :: w) t))
  map_smul' c F := funext (fun t =>
    act_smul z x c (fun a b => F (b :: a :: w) t))

noncomputable def pushZ (z : Letter) : Word → Arr →ₗ[ℚ] SeqQ
  | [] => -((D z).comp (LinearMap.proj []))
  | j :: w => (pushZ z w).comp (pushX j) - correction z j w

noncomputable def R (i : Letter) : Module.End ℚ Arr :=
  if i < 7 then pushX i else LinearMap.pi (pushZ i)

theorem pushX_apply (i : Letter) (F : Arr) (w : Word) :
    pushX i F w = F (i :: w) := rfl

theorem R_x (i : Letter) (h : i < 7) : R i = pushX i := if_pos h
theorem R_z (i : Letter) (h : 7 ≤ i) (F : Arr) (w : Word) :
    R i F w = pushZ i w F := by simp only [R, if_neg (not_lt.mpr h), LinearMap.pi_apply]

theorem pushZ_nil (i : Letter) (F : Arr) : pushZ i [] F = -D i (F []) := rfl

theorem pushZ_cons (i j : Letter) (w : Word) (F : Arr) :
    pushZ i (j :: w) F = pushZ i w (pushX j F) -
      fun t => act i j (fun a b => F (b :: a :: w) t) := rfl

theorem R_cross (i j : Letter) (hi : 7 ≤ i) (hj : 4 ≤ j ∧ j < 7) (F : Arr) :
    R i (R j F) - R j (R i F) =
      fun w t => act i j (fun a b => R a (R b F) w t) := by
  funext w t
  rw [Pi.sub_apply, Pi.sub_apply, R_x j hj.2, pushX_apply, R_z i hi, R_z i hi,
    pushZ_cons, Pi.sub_apply, sub_sub_cancel]
  exact act_congrX i j _ _ (fun a b ha hb => by
    rw [R_x a ha.2, R_x b hb.2]; rfl) ⟨hi,hj⟩

/-- Read higher letters starting from the right. -/
noncomputable def runX : Word → Module.End ℚ Arr
  | [] => LinearMap.id
  | i :: v => (R i).comp (runX v)

theorem runX_append (u v : Word) (F : Arr) :
    runX (u ++ v) F = runX u (runX v F) := by
  induction u with
  | nil => rfl
  | cons a u ih => exact congrArg (R a) ih

noncomputable def upper (F : Arr) : Arr := fun w => runX w F []

def UpperOK (G : Arr) : Prop :=
  ∀ (u v y : Word) (i j : Letter), 7 ≤ i → (4 ≤ j ∧ j < 7) →
    G (u ++ i :: j :: v) y - G (u ++ j :: i :: v) y =
    act i j (fun a b => G (u ++ a :: b :: v) y)

theorem upper_ok (F : Arr) : UpperOK (upper F) := by
  intro u v y i j hi hj
  let L := (atPair [] y).comp (runX u)
  simp only [upper, runX_append]
  change L (R i (R j (runX v F))) - L (R j (R i (runX v F))) =
    act i j (fun a b => L (R a (R b (runX v F))))
  rw [← map_sub, R_cross i j hi hj]
  exact linear_act2 i j L (fun a b => R a (R b (runX v F)))

theorem runX_only (F : Arr) (v : Word) (h : tailX v) (w : Word) :
    runX v F w = F (v.reverse ++ w) := by
  induction v generalizing w with
  | nil => rfl
  | cons i v ih =>
    obtain ⟨hh, hv⟩ := h
    have hi : i < 7 := by rcases hh with rfl | rfl | rfl <;> decide
    rw [runX, LinearMap.comp_apply, R_x i hi, pushX_apply, ih hv]
    simp

theorem upper_only (F : Arr) (v : Word) (h : tailX v) :
    upper F v = F v.reverse := by simpa only [upper, List.append_nil] using runX_only F v h []

end A3
