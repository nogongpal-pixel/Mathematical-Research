import A3.Propagate
import A3.Seed

/-! The dual relations allow all accepted words to be assigned independently. -/
namespace A3

theorem initial_covariant (g : SeqQ) : Covariant (initial g) := by
  intro w
  simp only [initial, List.reverse_append, List.reverse_singleton, List.singleton_append,
    seed, if_true]

theorem extend_boundary (g : SeqQ) (i : Letter) (h2 : i ≠ 2) (h5 : i ≠ 5) (h6 : i ≠ 6) :
    step i (upper (initial g)) = 0 := by
  funext v
  obtain ⟨hc, hv⟩ := upper_boundary (initial g) (initial_covariant g)
    (fun w => seed_clean g w.reverse) v
  by_cases hi : i < 4
  · exact funext (fun y => (step_y i hi _ v y).trans (clean_first hc i hi h2 y))
  · have h := le_of_not_gt hi
    have aux : ∀ a : Fin 9, 4 ≤ a → a ≠ 5 → a ≠ 6 → a = 4 ∨ 7 ≤ a := by decide
    rw [step_h i h, hv i (aux i h h5 h6), neg_add_cancel]
    rfl

theorem extend_admissible (g : SeqQ) : Admissible (extend g) := by
  refine ⟨lower_adj _ (upper_ok (initial g)), fun i h2 h5 h6 v => ?_⟩
  rw [extend, lower, readY, LinearMap.comp_apply, extend_boundary g i h2 h5 h6, map_zero]
  rfl

/-- Restricting to one length commutes with all local equations. -/
theorem extend_homogeneous (n : ℕ) (g : SeqQ) (hg : supported n g) :
    ∃ f ∈ space, (∀ w, Normal w → f w = g w) ∧ supported n f := by
  refine ⟨_, homogeneous (extend_admissible g) n, ?_, fun w h => if_neg h⟩
  intro w h
  split
  · exact extend_normal g w h
  · exact (hg w (by assumption)).symm

end A3
