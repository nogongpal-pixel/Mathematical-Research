import A3.Space
import A3.Action

namespace A3

/-- Vanishing on initial 0, initial 1, and on every prefix of the
form {1,2}*3, including the prefix 3. -/
def Clean (f : SeqQ) : Prop :=
  (∀ v, f (0::v) = 0) ∧
  (∀ v, f (1::v) = 0) ∧
  ∀ p : Word, (∀ y ∈ p, y = 1 ∨ y = 2) → ∀ v, f (p ++ 3::v) = 0

private theorem clean_triple (i : Letter) (hi : i = 4 ∨ 7 ≤ i) : i = 4 ∨ i = 7 ∨ i = 8 := by
  unfold Letter at *; omega

private theorem D_if_zero (i : Letter) (f : SeqQ) (h : ∀ t, f t = 0) (v : Word) :
    D i f v = 0 :=
  congrFun ((congrArg (D i) (show f = 0 from funext h)).trans (map_zero _)) v

private def Early (f : SeqQ) : Prop :=
  ∀ p : Word, (∀ y ∈ p, y = 1 ∨ y = 2) → ∀ v, f (p ++ 3::v) = 0

private theorem early_D (i : Letter) (hi : i = 4 ∨ 7 ≤ i) (f : SeqQ) (h : Early f)
    (p : Word) (hp : ∀ y ∈ p, y = 1 ∨ y = 2) (v : Word) :
    D i f (p ++ 3::v) = 0 := by
  induction p generalizing f with
  | nil =>
    have h3 : ∀ t, f (3::t) = 0 := h [] (by simp)
    have h13 : ∀ t, f (1::3::t) = 0 := h [1] (by simp)
    have h23 : ∀ t, f (2::3::t) = 0 := h [2] (by simp)
    rw [List.nil_append, D_cons, D_if_zero i _ h3 v]
    rcases clean_triple i hi with rfl | rfl | rfl <;> simp [act, br, h3, h13, h23]
  | cons y p ih =>
    have h' : Early (fun t => f (y::t)) :=
      fun q hq => h (y::q) (List.forall_mem_cons.mpr ⟨hp y (by simp), hq⟩)
    rw [List.cons_append, D_cons, ih _ h' (fun a ha => hp a (List.mem_cons_of_mem _ ha))]
    have h3 : ∀ t, f (3::t) = 0 := h [] (by simp)
    have h13 : ∀ t, f (1::3::t) = 0 := h [1] (by simp)
    have h23 : ∀ t, f (2::3::t) = 0 := h [2] (by simp)
    rcases hp y (List.mem_cons_self ..) with rfl | rfl <;>
      rcases clean_triple i hi with rfl | rfl | rfl <;> simp [act, br, h3, h13, h23]

private theorem tailR_no_three (p : Word) (hp : ∀ y ∈ p, y = 1 ∨ y = 2) (v : Word) :
    ¬tailR (p ++ 3::v) := by
  induction p with
  | nil => simp [tailR]
  | cons y p ih =>
    rcases hp y (List.mem_cons_self ..) with rfl | rfl <;>
      simp [tailR, ih (fun a ha => hp a (List.mem_cons_of_mem _ ha))]

theorem clean_D (i : Letter) (hi : i = 4 ∨ 7 ≤ i) (f : SeqQ) (h : Clean f) :
    Clean (D i f) := by
  refine ⟨fun v => ?_, fun v => ?_, early_D i hi f h.2.2⟩
  · rw [D_cons, D_if_zero i _ h.1 v]
    have h3 : ∀ t, f (3::t) = 0 := h.2.2 [] (by simp)
    rcases clean_triple i hi with rfl | rfl | rfl <;> simp [act, br, h.1, h.2.1, h3]
  · rw [D_cons, D_if_zero i _ h.2.1 v]
    have h3 : ∀ t, f (3::t) = 0 := h.2.2 [] (by simp)
    rcases clean_triple i hi with rfl | rfl | rfl <;> simp [act, br, h.2.1, h3]

theorem clean_sub {f g : SeqQ} (hf : Clean f) (hg : Clean g) : Clean (f-g) :=
  ⟨fun v => by simp only [Pi.sub_apply, hf.1 v, hg.1 v, sub_zero],
   fun v => by simp only [Pi.sub_apply, hf.2.1 v, hg.2.1 v, sub_zero],
   fun p hp v => by simp only [Pi.sub_apply, hf.2.2 p hp v, hg.2.2 p hp v, sub_zero]⟩

theorem clean_neg {f : SeqQ} (hf : Clean f) : Clean (-f) :=
  ⟨fun v => by simp only [Pi.neg_apply, hf.1 v, neg_zero],
   fun v => by simp only [Pi.neg_apply, hf.2.1 v, neg_zero],
   fun p hp v => by simp only [Pi.neg_apply, hf.2.2 p hp v, neg_zero]⟩

theorem clean_act (i j : Letter) (F : Letter → Letter → SeqQ) (h : ∀ a b, Clean (F a b)) :
    Clean (fun t => act i j (fun a b => F a b t)) :=
  ⟨fun v => by simp only [(h _ _).1 v, act_zero],
   fun v => by simp only [(h _ _).2.1 v, act_zero],
   fun p hp v => by simp only [(h _ _).2.2 p hp v, act_zero]⟩

theorem clean_first {f : SeqQ} (hf : Clean f) (i : Letter) (hi : i < 4) (hne : i ≠ 2) (v : Word) :
    f (i::v) = 0 := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 3 by unfold Letter at *; omega) with rfl | rfl | rfl
  · exact hf.1 v
  · exact hf.2.1 v
  · exact hf.2.2 [] (by simp) v

open scoped Classical in
theorem clean_init (g : SeqQ) (x : Word) :
    Clean (fun y => if Normal (y ++ x) then g (y ++ x) else 0) := by
  refine ⟨fun v => ?_, fun v => ?_, fun p hp v => ?_⟩
  · simp [Normal]
  · simp [Normal]
  · cases p with
    | nil => simp [Normal]
    | cons y p =>
      have hn := tailR_no_three p (fun a ha => hp a (List.mem_cons_of_mem _ ha)) (v ++ x)
      rcases hp y (List.mem_cons_self ..) with rfl | rfl <;> simp [Normal, hn]

end A3
