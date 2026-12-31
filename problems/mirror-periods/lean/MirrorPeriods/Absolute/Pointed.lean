module

public import MirrorPeriods.Absolute.Span

/-!
# A single positive integral grading for all Cayley supports
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.AS

open MirrorPeriods.Lattice Variables Rows

variable {α β ι : Type} [Fintype ι]

def sqZ (u : ι → ℤ) : ℤ := ∑ i, (u i)^2

def dotZ (u w : ι → ℤ) : ℤ := ∑ i, u i * w i

theorem sqZ_nn (u : ι → ℤ) : 0 ≤ sqZ u := sum_nonneg fun i _ => sq_nonneg (u i)

theorem sqZ_pos {u : ι → ℤ} (hu : u ≠ 0) : 0 < sqZ u := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero hi⟩

theorem sqZ_sub (u w : ι → ℤ) : sqZ (u-w) = sqZ u - 2 * dotZ u w + sqZ w := by
  simp only [sqZ,dotZ,Pi.sub_apply,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun _ _ => ?_
  ring

variable [Fintype α] {v : α → ι → ℤ} {m : α → ℤ}

def bias (v : α → ι → ℤ) : ℤ := 1 + ∑ x, sqZ (v x)

theorem sqZ_lt (v : α → ι → ℤ) (x : α) : sqZ (v x) < bias v := by
  have h : sqZ (v x) ≤ ∑ y, sqZ (v y) := single_le_sum (fun _ _ => sqZ_nn _) (mem_univ _)
  unfold bias
  omega

def grading (v : α → ι → ℤ) : (α → ℤ) →+ ℤ where
  toFun m := ∑ x, m x * (bias v + sqZ (v x))
  map_zero' := by simp
  map_add' _ _ := by simp [add_mul,sum_add_distrib]

theorem dotZ_zero (hr : relation v m = 0) (w : ι → ℤ) :
    ∑ x, m x * dotZ (v x) w = 0 := by
  simp only [dotZ,mul_sum,← mul_assoc]
  rw [sum_comm]
  refine sum_eq_zero fun i _ => ?_
  rw [← sum_mul]
  have h := congrFun hr i
  simp only [relation,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,Pi.zero_apply] at h
  rw [h,zero_mul]

theorem grading_shift (hr : relation v m = 0) (j : α) :
    grading v m = (∑ x, m x) * (bias v - sqZ (v j)) +
      ∑ x, m x * sqZ (v x - v j) := by
  rw [grading,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  have he (x : α) : m x * sqZ (v x - v j) =
      m x * sqZ (v x) - 2 * (m x * dotZ (v x) (v j)) + m x * sqZ (v j) := by
    rw [sqZ_sub]
    ring
  simp only [he,mul_add,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,dotZ_zero hr]
  ring

theorem grading_plain (hm : ∀ x, 0 ≤ m x) (hn : m ≠ 0) (v : α → ι → ℤ) :
    0 < grading v m := by
  have hh (x : α) : 0 < bias v + sqZ (v x) :=
    add_pos_of_pos_of_nonneg ((sqZ_nn _).trans_lt (sqZ_lt v x)) (sqZ_nn _)
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
  exact sum_pos' (fun i _ => mul_nonneg (hm i) (hh i).le)
    ⟨x,mem_univ _,mul_pos (lt_of_le_of_ne (hm x) (Ne.symm hx)) (hh x)⟩

variable [Fintype β] [DecidableEq β] {ρ : α → β}

omit [Fintype ι] in
theorem rows_nonnegative (hm : ∀ i, 0 ≤ ∑ x ∈ row ρ i, m x) :
    0 ≤ ∑ x, m x := by
  rw [← sum_fiberwise univ ρ m]
  exact sum_nonneg fun i _ => hm i

theorem grading_special (hv : ∀ x y, ρ x = ρ y → v x = v y → x = y)
    (hr : relation v m = 0) (hn : m ≠ 0) (j : α) (hm : ∀ x, x ≠ j → 0 ≤ m x)
    (ht : ∀ i, 0 ≤ ∑ x ∈ row ρ i, m x) : 0 < grading v m := by
  classical
  by_cases hj : 0 ≤ m j
  · exact grading_plain (fun x => if h : x = j then h ▸ hj else hm x h) hn _
  rw [grading_shift hr j]
  refine add_pos_of_nonneg_of_pos (mul_nonneg (rows_nonnegative ht)
    (sub_nonneg.mpr (sqZ_lt v j).le)) ?_
  refine sum_pos' ?_ ?_
  · intro x _
    by_cases hx : x = j
    · simp [hx,sqZ]
    exact mul_nonneg (hm _ hx) (sqZ_nn _)
  have hp := ht (ρ j)
  rw [← full_row ρ j,sum_insert (self_not_mem ρ j)] at hp
  have hs : 0 < ∑ x ∈ peers ρ j, m x := by omega
  obtain ⟨x,hx,hxp⟩ := exists_ne_zero_of_sum_ne_zero hs.ne'
  obtain ⟨hneq,he⟩ := mem_peers.mp hx
  exact ⟨x,mem_univ _,mul_pos (lt_of_le_of_ne (hm x hneq) hxp.symm) (sqZ_pos (sub_ne_zero.mpr (fun e => hneq (hv _ _ he e))))⟩

def cayleyDegree (a : α → ι → ℤ) (b : β → ι → ℤ) (ρ : α → β) :
    (β ⊕ α → ℤ) →+ ℤ where
  toFun l := grading (shifted a b ρ) fun x => l (.inr x)
  map_zero' := map_zero _
  map_add' _ _ := map_add _ _ _

def CombinedSupport (a : α → ι → ℤ) (b : β → ι → ℤ) (ρ : α → β) (l : β ⊕ α → ℤ) : Prop :=
  CayleyRelation a b ρ l ∧ ∃ p, nsupp p (initial+l) = nsupp p initial

variable {a : α → ι → ℤ} {b : β → ι → ℤ}

/-- A common positive functional, not just a different grading in each chart. -/
theorem cayleyDegree_pos (ha : ∀ x y, ρ x = ρ y → a x = a y → x = y)
    {l : β ⊕ α → ℤ} (h : CombinedSupport a b ρ l) (hne : l ≠ 0) :
    0 < cayleyDegree a b ρ l := by
  obtain ⟨hl,p,hp⟩ := h
  let m := fun x => l (.inr x)
  have he : adjoin ρ m = l := recover hl
  have hm : m ≠ 0 := fun h => hne (by rw [← he,h,map_zero])
  have hr : relation (shifted a b ρ) m = 0 := (cayley_iff _ _ _ _).mp (by rw [he]; exact hl)
  obtain ⟨hb,hx⟩ := (nsupp_eq _ _).mp hp
  change 0 < grading (shifted a b ρ) m
  rcases p with _|i|j
  · exact grading_plain (fun x => hx x (by simp)) hm _
  · exact grading_plain (fun x => hx x (by simp)) hm _
  refine grading_special (ρ := ρ) ?_ hr hm j (fun x h => hx x (by simp [h.symm])) ?_
  · intro x y hy hxy
    apply ha x y hy
    simpa only [shifted,hy,sub_left_inj] using hxy
  intro i
  have ht := hb i (by simp)
  exact neg_nonpos.mp (show -(∑ x ∈ row ρ i, m x) ≤ 0 by
    change adjoin ρ m (.inl i) ≤ 0
    rwa [he])

omit [Fintype β] [DecidableEq β] in
theorem realDegree (a : α → ι → ℤ) (b : β → ι → ℤ) (ρ : α → β) :
    ∃ L : (β ⊕ α → ℝ) →ₗ[ℝ] ℝ,
      ∀ l : β ⊕ α → ℤ, L (embed l) = (cayleyDegree a b ρ l : ℝ) := by
  let w := fun x => bias (shifted a b ρ) + sqZ (shifted a b ρ x)
  refine ⟨∑ x, (w x:ℝ) • LinearMap.proj (.inr x), fun l => ?_⟩
  simp [cayleyDegree,grading,w,LinearMap.sum_apply,embed,mul_comm]

theorem common_grading (ha : ∀ x y, ρ x = ρ y → a x = a y → x = y) :
    ∃ L : (β ⊕ α → ℝ) →ₗ[ℝ] ℝ, ∀ l, CombinedSupport a b ρ l → l ≠ 0 → 1 ≤ L (embed l) := by
  obtain ⟨L,hL⟩ := realDegree a b ρ
  refine ⟨L,fun l h hn => ?_⟩
  rw [hL]
  have hz := cayleyDegree_pos ha h hn
  exact_mod_cast (show 1 ≤ cayleyDegree a b ρ l by omega)

theorem pointed {τ : Type} (ha : ∀ x y, ρ x = ρ y → a x = a y → x = y)
    (s : Finset τ) (l : τ → β ⊕ α → ℤ) (w : τ → ℝ)
    (hs : ∀ i ∈ s, CombinedSupport a b ρ (l i)) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hz : ∑ i ∈ s, w i • embed (l i) = 0) :
    ∀ i ∈ s, 0 < w i → l i = 0 := by
  obtain ⟨L,hL⟩ := common_grading (b := b) ha
  have ha' : ∀ i ∈ s, 0 ≤ w i * L (embed (l i)) := by
    intro i hi
    by_cases h : l i = 0
    · simp [h]
    exact mul_nonneg (hw i hi) (zero_le_one.trans (hL _ (hs i hi) h))
  have he := congrArg L hz
  rw [map_sum,map_zero] at he
  simp only [map_smul,smul_eq_mul] at he
  intro i hi hp
  by_contra hn
  exact (mul_pos hp (zero_lt_one.trans_le (hL _ (hs i hi) hn))).ne'
    ((sum_eq_zero_iff_of_nonneg ha').mp he i hi)

end MirrorPeriods.AS
