/- Model ID: GPT-6 (exact ID unavailable) -/
import Characters

namespace BKN.Locality

/-- A point in the generic set detects every nonzero row simultaneously.
Thus a tail vanishing there vanishes everywhere with the same bound. -/
theorem uniformTail {X : Type*} [TopologicalSpace X] [BaireSpace X] [Nonempty X]
    {G : Set X} (hOpen : IsOpen G) (hDense : Dense G)
    (P : ℕ → X → ℂ) (hCont : ∀ n, Continuous (P n))
    (hRows : ∀ n, (∃ x, P n x ≠ 0) → Dense {x | P n x ≠ 0})
    (hTail : ∀ x ∈ G, ∃ N, ∀ n ≥ N, P n x = 0) :
    ∃ N, ∀ n ≥ N, ∀ x, P n x = 0 :=
  let U : ℕ → Set X := fun n => {_x | ∀ y, P n y = 0} ∪ {x | P n x ≠ 0}
  let ho : ∀ n, IsOpen (U n) := fun n =>
    isOpen_const.union (isOpen_ne_fun (hCont n) continuous_const)
  let hd : ∀ n, Dense (U n) := fun n =>
    Classical.byCases (p := ∀ y, P n y = 0)
      (fun h => dense_univ.mono fun _ _ => Or.inl h)
      (fun h => (hRows n (not_forall.mp h)).mono fun _ hx => Or.inr hx)
  let hAll := BaireSpace.baire_property U ho hd
  let ⟨x, hx, hxAll⟩ := (hDense.inter_of_isOpen_left hAll hOpen).nonempty
  let ⟨N, hN⟩ := hTail x hx
  ⟨N, fun n hn => Or.resolve_right (Set.mem_iInter.mp hxAll n) (not_not.mpr (hN n hn))⟩

end BKN.Locality
