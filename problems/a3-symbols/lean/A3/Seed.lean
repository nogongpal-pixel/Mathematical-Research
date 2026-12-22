import A3.Lower
import A3.Clean

/-! An arbitrary table on the normal words extends to a covariant
coefficient array on the ordered Y and X blocks. -/
namespace A3

open scoped Classical

def freeX : Word → Prop
  | [] => True
  | i :: w => (i = 5 ∨ i = 6) ∧ tailX w

theorem split_blocks (w : Word) (h : tailY w ∨ tailR w ∨ Normal w) :
    ∃ y x : Word, (∀ j ∈ y, j < 4) ∧ freeX x ∧ w = y ++ x := by
  induction w with
  | nil => exact ⟨[], [], by simp, trivial, rfl⟩
  | cons i w ih =>
    have lo (hl : i < 4) (hh : tailY w ∨ tailR w ∨ Normal w) :
        ∃ y x : Word, (∀ j ∈ y, j < 4) ∧ freeX x ∧ i :: w = y ++ x := by
      obtain ⟨y, x, hy, hx, hw⟩ := ih hh
      exact ⟨i::y, x, List.forall_mem_cons.mpr ⟨hl,hy⟩, hx, congrArg (List.cons i) hw⟩
    have up (hh : (i = 5 ∨ i = 6) ∧ tailX w) :
        ∃ y x : Word, (∀ j ∈ y, j < 4) ∧ freeX x ∧ i :: w = y ++ x :=
      ⟨[],i::w,by simp,hh,rfl⟩
    simp only [tailY, tailR, Normal] at h
    rcases h with (⟨hh, t⟩ | h) | (⟨hh,t⟩ | ⟨rfl,t⟩ | h) | (⟨rfl,t⟩ | h)
    · exact lo (by rcases hh with rfl | rfl | rfl | rfl <;> decide) (.inl t)
    · exact up h
    · exact lo (by rcases hh with rfl | rfl <;> decide) (.inr (.inl t))
    · exact lo (by decide) (.inl t)
    · exact up h
    · exact lo (by decide) (.inr (.inl t))
    · exact up h

noncomputable def clipped (g : SeqQ) (x y : Word) : ℚ :=
  if Normal (y ++ x) then g (y ++ x) else 0

noncomputable def seed (g : SeqQ) : Word → SeqQ
  | [] => clipped g []
  | i :: w => if i = 4 then -D 4 (seed g w) else clipped g (i::w)

theorem seed_clean (g : SeqQ) (x : Word) : Clean (seed g x) := by
  induction x with
  | nil => exact clean_init g []
  | cons i w ih =>
    by_cases h : i = 4
    · rw [seed, if_pos h]
      exact clean_neg (clean_D 4 (.inl rfl) _ ih)
    · rw [seed, if_neg h]
      exact clean_init g (i :: w)

theorem seed_free (g : SeqQ) (x : Word) (h : freeX x) : seed g x = clipped g x := by
  cases x with
  | nil => rfl
  | cons i w =>
    have ne : i ≠ 4 := by rcases h.1 with rfl | rfl <;> decide
    rw [seed, if_neg ne]

theorem readY_low (y : Word) (h : ∀ i ∈ y, i < 4) (G : Arr) (v t : Word) :
    readY y G v t = G v (y ++ t) := by
  induction y generalizing G with
  | nil => rfl
  | cons i y ih =>
    obtain ⟨hi,hy⟩ := List.forall_mem_cons.mp h
    exact (ih hy (step i G)).trans (step_y i hi G v (y ++ t))

theorem readY_high (x : Word) (h : tailX x) (G : Arr) (v : Word) :
    readY x G v [] = G (x ++ v) [] := by
  induction x generalizing G with
  | nil => rfl
  | cons i x ih =>
    obtain ⟨hi, hx⟩ := h
    have h4 : (4 : Letter) ≤ i := by rcases hi with rfl | rfl | rfl <;> decide
    rw [readY, LinearMap.comp_apply, ih hx, step_h i h4, Pi.add_apply, D_nil, add_zero]
    rfl

noncomputable def initial (g : SeqQ) : Arr := fun w => seed g w.reverse

noncomputable def extend (g : SeqQ) : SeqQ := lower (upper (initial g))

theorem extend_normal (g : SeqQ) (w : Word) (h : Normal w) :
    extend g w = g w := by
  obtain ⟨y,x,hy,hx,rfl⟩ := split_blocks w (.inr (.inr h))
  have ht : tailX x := by
    cases x with
    | nil => trivial
    | cons i x => exact ⟨.inr hx.1,hx.2⟩
  simp only [extend, lower, readY_append, readY_high x ht, readY_low y hy, List.append_nil,
    upper_only _ x ht, initial, List.reverse_reverse, seed_free g x hx, clipped, if_pos h]

end A3
