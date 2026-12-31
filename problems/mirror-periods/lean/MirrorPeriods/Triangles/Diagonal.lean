module

public import MirrorPeriods.Triangles.Faces
public import MirrorPeriods.Triangles.Middle
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Option

/-!
# Counting along a fixed difference
-/

@[expose] public section
namespace MirrorPeriods.Triangles

variable {a c k : ℕ}


theorem interior_or_image (hk : 0 < k) (ha : (k+1)^2 < a) (z : Pairs a (a+k)) :
    (∃ v, faces (in_range hk ha.le) v = z) ∨
      (k = 1 ∧ z.val.1.parts = halves a ∧ z.val.2.parts = halves (a+k)) := by
  rw [faces_iff]
  by_cases hx : largest z.val.1.parts = a
  · exact Or.inl (Or.inl hx)
  by_cases hy : largest z.val.2.parts = a
  · exact Or.inl (Or.inr hy)
  exact Or.inr (middle hk ha z.property (lt_of_le_of_ne (top_le _) hx)
    (lt_of_le_of_ne z.property.second hy))

theorem faces_bijective (hk : 1 < k) (ha : (k+1)^2 < a) :
    Function.Bijective (faces (in_range (Nat.zero_lt_of_lt hk) ha.le)) := by
  refine ⟨faces_inj _, fun z => ?_⟩
  exact (interior_or_image (Nat.zero_lt_of_lt hk) ha z).resolve_right (fun h => hk.ne' h.1)

def centre (h : 3 ≤ a) : Pairs a (a+1) := ⟨⟨_,_⟩,centralPair h⟩

theorem misses_centre (w : Range a 1) (h : 3 ≤ a) (v : Faces a 1) :
    faces w v ≠ centre h := by
  intro he
  have ht := (faces_iff w (centre h)).mp ⟨v,he⟩
  change largest (halves a) = a ∨ largest (halves (a+1)) = a at ht
  rw [halves_largest, halves_largest] at ht
  omega

def supplemented (w : Range a 1) (h : 3 ≤ a) : Option (Faces a 1) → Pairs a (a+1)
  | none => centre h
  | some v => faces w v

theorem supp_bijective (ha : (1+1)^2 < a) :
    Function.Bijective (supplemented (in_range (by decide) ha.le) (by omega)) := by
  constructor
  · rintro (_|v) (_|u) he
    · rfl
    · exact False.elim (misses_centre (in_range (by decide) ha.le) (by omega) u he.symm)
    · exact False.elim (misses_centre (in_range (by decide) ha.le) (by omega) v he)
    exact congrArg some (faces_inj (in_range (by decide) ha.le) he)
  intro z
  rcases interior_or_image (by decide : 0 < 1) ha z with ⟨v,hv⟩ | ⟨_,hx,hy⟩
  · exact ⟨some v,hv⟩
  exact ⟨none,Pairs.ext hx.symm hy.symm⟩

/-- Exact count with the possible central correction. -/
theorem diagonal_count (hk : 0 < k) (ha : (k+1)^2 < a) :
    count a (a+k) = fullCount k a + count k a + if k = 1 then 1 else 0 := by
  classical
  by_cases h : k = 1
  · subst k
    have he := Fintype.card_congr (Equiv.ofBijective _ (supp_bijective ha))
    rw [Fintype.card_option, Fintype.card_sum] at he
    exact he.symm
  have he := Fintype.card_congr (Equiv.ofBijective _ (faces_bijective (by omega) ha))
  rw [Fintype.card_sum] at he
  rw [ite_eq_right h,add_zero]
  exact he.symm

theorem diagonal_step (hk : 0 < k) (ha : (k+1)^2 < a) :
    count (a+k) (a+k+k) = count a (a+k) := by
  have h₁ := (in_range hk ha.le).twice
  have h₂ : k*(k-1) ≤ a := (Nat.mul_le_mul_left k (Nat.sub_le k 1)).trans
    (by rw [← sq]; exact (in_range hk ha.le).square)
  obtain ⟨hc,hf⟩ := counts_step hk h₁ h₂
  rw [diagonal_count hk (by omega : (k+1)^2 < a+k),diagonal_count hk ha,hc,hf]

/-- Gräfnitz, Conjecture 1.46 (2), again without a coprimality condition. -/
theorem fixed_difference (hk : 0 < k) (ha : (k+1)^2 < a)
    (hc : (k+1)^2 < c) (he : a%k = c%k) :
    count a (a+k) = count c (c+k) := by
  exact by_residue (fun i => count i (i+k)) (t := (k+1)^2+1)
    (fun _ h => diagonal_step hk h) ha hc he

end MirrorPeriods.Triangles
