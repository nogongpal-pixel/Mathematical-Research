module

public import MirrorPeriods.IndexExtra.PolynomialAction

/-!
# Freeness of the odd-order action along the coordinate divisors
-/

@[expose] public section
namespace MirrorPeriods.Index

variable {n : ℕ} {g : Diagonal n} {z : ℂˣ} {x : Ambient n} {j : Coord n}

/-- Outside the intersections of pairs of coordinate hyperplanes. -/
def OffPairs (x : Ambient n) : Prop := ∃ j, ∀ i, i ≠ j → x i ≠ 0

theorem surviving_edge (j : Coord n) :
    ∃ i : Position n, Sum.inr i ≠ j ∧ Sum.inr (arrowTarget i) ≠ j := by
  rcases j with s|i
  · exact ⟨firstSlot n,by simp⟩
  exact ⟨arrowTarget i,by simp [target_ne,target_twice_ne]⟩

theorem predecessor (i : Position n) : ∃ p : Position n, arrowTarget p = i :=
  Finite.surjective_of_injective (target_injective (n := n)) i

theorem nonzero_factor (he : translate (actionFactor g.val) x = translate (scaleFactor z) x)
    (i : Position n) (hi : x (.inr i) ≠ 0) :
    g.val.2 i = z^weightAt i := by
  have h := congrFun he (.inr i)
  exact Units.ext (mul_right_cancel₀ hi h)

theorem factor_root (hf : ∀ i : Position n, Sum.inr i ≠ j → g.val.2 i = z^weightAt i) :
    z^loopDegree n = 1 := by
  obtain ⟨i,hi,ht⟩ := surviving_edge j
  have hg : Preserves g.val := g.property
  rw [← weight_equation i,zpow_add,zpow_mul',← hf i hi,← hf _ ht]
  exact hg.2 _

theorem complete_body (hf : ∀ i : Position n, Sum.inr i ≠ j → g.val.2 i = z^weightAt i)
    (i : Position n) : g.val.2 i = z^weightAt i := by
  by_cases hi : Sum.inr i ≠ j
  · exact hf i hi
  obtain ⟨p,hp⟩ := predecessor i
  have hh : Sum.inr p ≠ j := by
    rw [← not_not.mp hi, ← hp]
    exact fun h => target_ne p (Sum.inr.inj h.symm)
  have hg : Preserves g.val := g.property
  have he := hg.2 p
  rw [hf p hh,hp] at he
  apply mul_left_cancel (a := (z ^ weightAt p) ^ beta p)
  rw [he,← zpow_mul',← zpow_add,← hp,weight_equation]
  exact (factor_root hf).symm

theorem body_kernel (hn : 2 ≤ n) (hg : project n g ∈ restricted n)
    (hf : ∀ i, g.val.2 i = z ^ weightAt i) : project n g = 1 := by
  have hz := scaling_root hf
  have hη : project n g ^ multiplier n = 1 := by
    rw [← map_zpow (project n) g,project_trivial]
    refine ⟨z^multiplier n,fun _ => ?_,fun i => ?_⟩
    · have h : Preserves g.val := g.property
      rw [coe_square_zpow,h.1,← zpow_mul]
      exact hz.symm
    rw [coe_body_zpow,hf,← zpow_mul,zpow_mul']
  have hm := (restricted_iff hn _).mp hg
  obtain ⟨r,hr⟩ := m_bezout n
  have h := congrArg (fun t : ℤ => project n g^t) hr
  simpa only [zpow_one,zpow_add (project n g),zpow_mul (project n g),hm,hη,
    one_zpow (α := Toric n),one_mul (1:Toric n)] using h

theorem free_off_pairs (hn : 2 ≤ n) (hg : project n g ∈ restricted n)
    (hx : OffPairs x)
    (he : translate (actionFactor g.val) x = translate (scaleFactor z) x) :
    project n g = 1 := by
  obtain ⟨j,hj⟩ := hx
  apply body_kernel hn hg (z := z)
  exact complete_body (j := j) (fun i hi => nonzero_factor he i (hj _ hi))

theorem weighted_free_off_pairs (hx : OffPairs x) (he : translate (scaleFactor z) x = x) :
    z = 1 := by
  obtain ⟨j,hj⟩ := hx
  obtain ⟨i,hi,hw⟩ := primitive_off j
  have ht := congrFun he i
  simp only [translate,scaleFactor,hw,zpow_one] at ht
  exact Units.ext (mul_right_cancel₀ (hj i hi) (ht.trans (one_mul (x i)).symm))

open Finset

theorem pair_survives (hn : 2 ≤ n) (ho : n%2 = 1) (i j : Position n) :
    ∃ k : Position n, i ≠ k ∧ i ≠ arrowTarget k ∧ j ≠ k ∧ j ≠ arrowTarget k := by
  obtain ⟨a,ha⟩ := predecessor i
  obtain ⟨b,hb⟩ := predecessor j
  have hl : 4 < Fintype.card (Position n) := by
    unfold Position
    rw [Fintype.card_fin]
    have h := loop_variable_count hn
    rw [ite_eq_left ho] at h
    omega
  have ht : ∃ k : Position n, k ∉ ({i,j,a,b} : Finset _) := by
    by_contra! he
    apply hl.not_ge
    rw [← card_univ]
    exact (card_le_card (show univ ⊆ ({i,j,a,b} : Finset _) from fun k _ => he k)).trans card_le_four
  obtain ⟨k,hk⟩ := ht
  simp only [mem_insert,mem_singleton,not_or] at hk
  refine ⟨k,Ne.symm hk.1,?_,Ne.symm hk.2.1,?_⟩
  · rw [← ha]; exact fun h => hk.2.2.1 (target_injective h.symm)
  rw [← hb]; exact fun h => hk.2.2.2 (target_injective h.symm)

theorem pair_probe (hn : 2 ≤ n) (i j : Coord n) :
    ∃ k : Coord n, probe k i = 0 ∧ probe k j = 0 := by
  rcases i with s|i <;> rcases j with t|j
  · exact ⟨.inr (firstSlot n),by simp [probe]⟩
  · exact ⟨.inr (arrowTarget j),by simp [probe,Ne.symm (target_ne j),Ne.symm (target_twice_ne j)]⟩
  · exact ⟨.inr (arrowTarget i),by simp [probe,Ne.symm (target_ne i),Ne.symm (target_twice_ne i)]⟩
  by_cases ho : n%2=1
  · obtain ⟨k,h₁,h₂,h₃,h₄⟩ := pair_survives hn ho i j
    exact ⟨.inr k,by simp [probe,h₁,h₂,h₃,h₄]⟩
  exact ⟨.inl (squareSlot ho),by simp [probe]⟩

/-- No coordinate subspace obtained by deleting two coordinates
is contained in the affine cone. This includes dimension two. -/
theorem no_pair_contained (hn : 2 ≤ n) (i j : Coord n) :
    ∃ x : Ambient n, x i = 0 ∧ x j = 0 ∧ potential x ≠ 0 := by
  obtain ⟨k,hi,hj⟩ := pair_probe hn i j
  exact ⟨probe k,hi,hj,by rw [potential_probe]; exact one_ne_zero⟩

end MirrorPeriods.Index
