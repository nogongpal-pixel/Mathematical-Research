module

public import MirrorPeriods.TrianglesExtra.Slopes

/-!
# Level multiplicities and the case of a unit initial slope
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Triangles.ZM

structure Ridge (a : ℕ) (T : ℕ → ℤ) : Prop where
  shape : Concave a T
  size : 4 ≤ a
  zero : T 0 = 0
  endpt : T a = 1
  pos : ∀ i, 1 ≤ i → i ≤ a → 0 < T i
  anti : Antitone (fun k => (hits a T k).card)

variable {T : ℕ → ℤ} {a b c i j k l r x y w : ℕ} {L R : Multiset ℕ}
theorem Stair.ridge (h : Stair a b w L R) (ha : 4 ≤ a) : Ridge a (roof b w R) := by
  refine ⟨roof_concave ..,ha,h.start,h.finish,fun _ => h.roof_pos,?_⟩
  intro i j hij
  simpa only [h.freq] using (show tall L j ≤ tall L i from tall_antitone L hij)

theorem Concave.upper (h : Concave a T) (ht : T 1 ≤ T 0 + 1) (hi : i ≤ a) :
    T i ≤ T 0 + i := by
  have hh (r : ℕ) (_ : 0 ≤ r) (hr : r < i) : T (r+1) - T r ≤ 1 := by
    have := h (Nat.zero_le r) (hr.trans_le hi)
    rw [zero_add] at this
    omega
  have := gain_le (Nat.zero_le i) hh
  omega

theorem Concave.from_start (h : Concave a T) (hi : i < a) (ht : T i < T (i+1)) :
    T 0 + (i+1:ℤ) ≤ T (i+1) := by
  have hh (r : ℕ) (_ : 0 ≤ r) (hr : r < i+1) : 1 ≤ T (r+1) - T r := by
    have := h (show r ≤ i by omega) hi
    omega
  have := le_gain (Nat.zero_le (i+1)) hh
  omega

theorem Concave.cross (h : Concave a T) (hi : i ≤ j) (hj : j ≤ a) :
    min (T 0 + i) (T j) ≤ T i := by
  by_cases he : T j ≤ T i
  · omega
  have ht := h.rise hi hj (by omega)
  have hlt : i < j := lt_of_le_of_ne hi (fun h => he (h ▸ le_rfl))
  cases i
  · simp
  rename_i i
  have hd := h (show i ≤ i+1 by omega) (hlt.trans_le hj)
  have hv := h.from_start (i:=i) (by omega) (by omega)
  omega

theorem Concave.cross_right (h : Concave a T) (hi : i ≤ j) (hj : j ≤ a) :
    min (T a + ((a:ℤ)-j)) (T i) ≤ T j := by
  have hx := h.reverse.cross (i:=a-j) (j:=a-i) (by omega) (by omega)
  rw [rev_rev T hj,rev_rev T (hi.trans hj),show rev a T 0 = T a by simp [rev]] at hx
  omega

theorem Ridge.interior (h : Ridge a T) (hi : 2 ≤ i) (hi' : i < a) (hs : 2 ≤ T (a-1)) :
    2 ≤ T i := by
  have hh := h.shape.cross (i:=i) (j:=a-1) (by omega) (by omega)
  rw [h.zero] at hh
  omega

theorem Ridge.at_most_two (h : Ridge a T) (hs : 2 ≤ T (a-1)) (k : ℕ) : (hits a T k).card ≤ 2 := by
  refine (h.anti (Nat.zero_le k)).trans ?_
  refine (card_le_card (t := {1,a}) ?_).trans card_le_two
  intro i hi
  rw [mem_hits] at hi
  simp only [mem_insert,mem_singleton]
  by_contra! he
  have := h.interior (i:=i) (by omega) (by omega) hs
  omega

theorem Ridge.flat (h : Ridge a T) (ht : T (a-1) = 1) (hi : 1 ≤ i) (hj : i ≤ a) : T i = 1 := by
  have hp := h.pos i hi hj
  have hu := h.shape.reverse.after (i:=0) (j:=a-i) (by omega) (by omega)
    (by simpa [rev,h.endpt] using ht.le)
  rw [rev_rev T hj,show rev a T 0 = T a by simp [rev],h.endpt] at hu
  omega

theorem Ridge.tent (h : Ridge a T) (ht : T 1 = 1) (hs : T (a-1) = 2) (hi : i ≤ a) :
    T i = min (i:ℤ) ((a:ℤ)+1-i) := by
  have hl := h.shape.upper (by rw [ht,h.zero]; omega : T 1 ≤ T 0 + 1) hi
  have hr := h.shape.reverse.upper (i:=a-i) (by simp [rev,h.endpt,hs]) (by omega)
  rw [rev_rev T hi,show rev a T 0 = T a by simp [rev],h.endpt] at hr
  have h₀ := h.zero
  have h₁ := h.endpt
  have ha := h.size
  by_contra! hh
  have hL : 1 ≤ i := by by_contra! hj; rw [show i = 0 by omega] at hh; omega
  have hp := h.pos i hL hi
  have hR : i < a := by by_contra! hj; rw [show i = a by omega] at hh; omega
  have h₁ₗ := h.shape.cross (i:=i-1) (j:=i) (by omega) hi
  have h₁ᵣ := h.shape.cross_right (i:=i-1) (j:=i) (by omega) hi
  have h₂ₗ := h.shape.cross (i:=i) (j:=i+1) (by omega) hR
  have h₂ᵣ := h.shape.cross_right (i:=i) (j:=i+1) (by omega) hR
  apply (h.at_most_two hs.ge (T i-1).toNat).not_gt
  apply two_lt_card.mpr
  refine ⟨i-1,?_,i,?_,i+1,?_,by omega,by omega,by omega⟩ <;> rw [mem_hits] <;> omega

theorem Ridge.above_one (h : Ridge a T) (ht : T 1 = 1) (hs : 3 ≤ T (a-1)) (hk : 1 ≤ k) :
    (hits a T k).card ≤ 1 := by
  refine (h.anti hk).trans ?_
  refine (card_le_card (t:={2}) ?_).trans (card_singleton _).le
  intro i hi
  rw [mem_hits] at hi
  rw [mem_singleton]
  have h₀ := h.zero
  have h₁ := h.endpt
  have h₂ : i < a := by by_contra! hj; rw [show i = a by omega] at hi; omega
  have hh := h.shape.cross (i:=i) (j:=a-1) (by omega) (by omega)
  have : i ≠ 1 := by intro he; rw [he] at hi; omega
  omega

theorem Ridge.ramp (h : Ridge a T) (ht : T 1 = 1) (hs : 3 ≤ T (a-1)) (hi : i < a) :
    T i = i := by
  induction i using Nat.strong_induction_on
  rename_i i ih
  by_cases hl : i < 2
  · rcases show i = 0 ∨ i = 1 by omega with rfl|rfl <;> simp [h.zero,ht]
  have hp := h.interior (i:=i) (by omega) hi (by omega)
  have hu := h.shape.upper (i:=i) (by rw [ht,h.zero]; omega) hi.le
  rw [h.zero] at hu
  by_contra! he
  let j := (T i).toNat
  have hj : j < i := by unfold j; omega
  have hx := ih j hj (by omega)
  have hh := card_le_one.mp (h.above_one ht hs (k:=j-1) (by unfold j; omega))
  apply hj.ne
  apply hh <;> rw [mem_hits] <;> unfold j at * <;> omega

theorem Ridge.once (h : Ridge a T) (hs : 2 ≤ T 1) : (hits a T 0).card = 1 := by
  apply card_eq_one.mpr
  refine ⟨a,?_⟩
  ext i
  rw [mem_hits,mem_singleton]
  have ha := h.size
  constructor
  · intro ht
    have := h.shape.cross_right ht.1.1 ht.1.2
    rw [h.endpt] at this
    omega
  rintro rfl
  exact ⟨⟨by omega,le_rfl⟩,by rw [h.endpt]; rfl⟩

theorem Stair.single (h : Stair a b w L R) (ha : 4 ≤ a) (hs : 2 ≤ roof b w R 1) : L = {a} := by
  have ht := (h.ridge ha).once hs
  rw [h.freq,tall_card h.lp] at ht
  obtain ⟨i,he⟩ := Multiset.card_eq_one.mp ht
  have hx := h.left
  rw [he,Multiset.sum_singleton] at hx
  rw [he,hx]

theorem Stair.every (h : Stair a b w L R) (ha : 4 ≤ a) (hs : 2 ≤ roof b w R 1) (k : ℕ) :
    (hits a (roof b w R) k).card = if k < a then 1 else 0 := by
  rw [h.freq,h.single ha hs,show ({a}:Multiset ℕ) = a ::ₘ 0 from rfl,tall_cons,tall_zero,zero_add]

theorem Ridge.perm (h : Ridge a T)
    (he : ∀ k : ℕ, (hits a T k).card = if k < a then 1 else 0) : ∃ c, Hill a c T := by
  have onto (x : ℤ) (hx : 0 ≤ x) (hy : x ≤ a) : ∃ i ≤ a, T i = x := by
    by_cases h0 : x = 0
    · exact ⟨0,Nat.zero_le _,h.zero.trans h0.symm⟩
    have hh := he (x-1).toNat
    rw [ite_eq_left (by omega)] at hh
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (hits a T (x-1).toNat).card by omega)
    rw [mem_hits] at hi
    exact ⟨i,hi.1.2,by omega⟩
  obtain ⟨c,hc,hp⟩ := onto a (by omega) le_rfl
  refine ⟨c,h.shape,hc,hp,?_,?_,onto⟩
  · intro i hi
    by_cases h0 : i = 0
    · rw [h0,h.zero]; omega
    have ht := h.pos i (by omega) hi
    have hmem : i ∈ hits a T (T i-1).toNat := mem_hits.mpr (by omega)
    have hx := card_pos.mpr ⟨_,hmem⟩
    rw [he] at hx
    split at hx <;> omega
  intro i hi j hj ht
  by_cases h0 : i = 0
  · by_contra! hn
    have := h.pos j (by omega) hj
    rw [h0,h.zero] at ht
    omega
  have hv := h.pos i (by omega) hi
  have hz : j ≠ 0 := by intro h0'; rw [h0',h.zero] at ht; omega
  have hm : (hits a T (T i-1).toNat).card ≤ 1 := by rw [he]; split <;> omega
  apply card_le_one.mp hm <;> rw [mem_hits] <;> omega

end MirrorPeriods.Triangles.ZM
