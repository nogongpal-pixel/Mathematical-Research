import A3.Upper
import A3.Clean

namespace A3

/-- The state stores the X prefix in reverse order, so appending 4 at
    the right corresponds to putting the annihilator at the front. -/
def Covariant (F : Arr) : Prop := ∀ w : Word, F (w ++ [4]) = -D 4 (F w)

private theorem front_pushX (j : Letter) {F : Arr} (hf : Covariant F) :
    Covariant (pushX j F) := fun w => hf (j :: w)

private theorem front_pushZ (i : Letter) (hi : 7 ≤ i) (w : Word) (F : Arr) (hf : Covariant F) :
    pushZ i (w ++ [4]) F = -D 4 (pushZ i w F) := by
  induction w generalizing F with
  | nil =>
    have zz : ∀ t, act i 4 (fun a b => F (b :: a :: []) t) = 0 :=
      fun t => ((by decide : ∀ z : Fin 9, 7 ≤ z → z = 7 ∨ z = 8) i hi).elim
        (fun he => by subst i; rfl) (fun he => by subst i; rfl)
    simp only [List.nil_append, pushZ_cons, pushZ_nil, pushX_apply, zz,
      show F [4] = -D 4 (F []) from hf [], map_neg, neg_neg, commuteZ i hi]
    exact sub_zero _
  | cons j w ih =>
    rw [List.cons_append, pushZ_cons, pushZ_cons i j w, ih _ (front_pushX j hf)]
    have t (a b : Letter) : F (b :: a :: (w ++ [4])) = -D 4 (F (b :: a :: w)) := hf (b :: a :: w)
    funext y
    simp only [t, Pi.neg_apply, Pi.sub_apply, map_sub, d_act, act_neg]
    ring

private theorem clean_pushZ (i : Letter) (hi : 7 ≤ i) (w : Word) (F : Arr)
    (hf : ∀ w, Clean (F w)) : Clean (pushZ i w F) := by
  induction w generalizing F with
  | nil => exact clean_neg (clean_D i (.inr hi) _ (hf []))
  | cons j w ih =>
    exact clean_sub
      (ih (pushX j F) (fun v => hf (j :: v)))
      (clean_act i j (fun a b => F (b :: a :: w)) (fun a b => hf (b :: a :: w)))

private theorem stable_R (i : Letter) (F : Arr)
    (hf : Covariant F ∧ ∀ w, Clean (F w)) :
    Covariant (R i F) ∧ ∀ w, Clean (R i F w) := by
  by_cases h : i < 7
  · exact (R_x i h).symm ▸ And.intro (front_pushX i hf.1) (fun w => hf.2 (i :: w))
  · have hz := le_of_not_gt h
    simp only [Covariant, R_z i hz]
    exact ⟨fun w => front_pushZ i hz w F hf.1, fun w => clean_pushZ i hz w F hf.2⟩

private theorem stable_runX (F : Arr) (h : Covariant F) (hc : ∀ w, Clean (F w)) :
    ∀ v : Word, Covariant (runX v F) ∧ ∀ w, Clean (runX v F w)
  | [] => ⟨h, hc⟩
  | i :: v => stable_R i (runX v F) (stable_runX F h hc v)

/-- The boundary condition persists through arbitrary further letters. -/
theorem upper_boundary (F : Arr) (h : Covariant F) (hc : ∀ w, Clean (F w)) (v : Word) :
    Clean (upper F v) ∧ (∀ i : Letter, i = 4 ∨ 7 ≤ i →
      upper F (i :: v) = -D i (upper F v)) := by
  refine ⟨(stable_runX F h hc v).2 [], fun i hi => ?_⟩
  rcases hi with rfl | hz
  · exact (stable_runX F h hc v).1 []
  · exact (R_z i hz (runX v F) []).trans (pushZ_nil i (runX v F))
end A3
