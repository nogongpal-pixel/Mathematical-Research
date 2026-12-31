module

public import MirrorPeriods.TrianglesExtra.Tags

/-!
# Constructive reversal of the decorated elementary move
-/

@[expose] public section
noncomputable section
open Multiset
namespace MirrorPeriods.Triangles.ZM

/-- The same equation at the two parallel slots, read in opposite directions.
After bending all other normals, each profile is unchanged. -/
structure Turn (n : V) (A B : Tags) (x y : ℕ) : Prop where
  prim : Prim n
  positive : 0 < x + y
  input : spread n A = (x:ℤ) + y
  output : spread n B = (x:ℤ) + y
  left : A n = attachPart x (B n)
  right : B (-n) = attachPart y (A (-n))
  top : largest (B n) ≤ x
  opposite : largest (A (-n)) ≤ y
  other : ∀ m, m ≠ n → m ≠ -n → B (bend n 1 m) = A m

variable {n m u v : V} {f g h : LP} {a b k l x y : ℕ} {L R : Multiset ℕ} {c p : ℤ}
variable {A B D : Tags}

theorem attach_injective (x : ℕ) : Function.Injective (attachPart x) := by
  intro L R h
  unfold attachPart at h
  split at h
  · exact h
  simpa using h

theorem Turn.forward (t : Turn n A B x y) (hm : Marks f A)
    (h : Move n c 1 f g) (hg : ¬bin n ∣ g) : Marks g B := by
  have hw := (hm.width_eq t.prim).trans t.input
  have hp := t.positive
  have hs := hm.1.independent t.prim (by omega)
  have hv : largest (parts n f) = x := by rw [hm.2,t.left,top_attach t.top]
  have hu : complement n f (parts n f) = y := by unfold complement; omega
  refine ⟨hm.1.step t.prim h hs hg,?_⟩
  intro m
  by_cases hl : m = n
  · subst m
    rw [h.parts_left hm.1 t.prim hg]
    apply attach_injective x
    rw [← hv,attach_rest (parts_pos n f),hv]
    rw [hm.2,t.left]
  by_cases hr : m = -n
  · subst m; rw [h.parts_right hm.1 t.prim hs hg,hu,hm.2,t.right]
  obtain ⟨m,rfl⟩ := (fan n 1).surjective m
  have h₁ : m ≠ n := fun he => hl (by simp [he])
  have h₂ : m ≠ -n := fun he => hr (by simp [he])
  rw [fan_apply,h.parts_other hm.1 t.prim h₁ h₂,t.other m h₁ h₂,hm.2]

theorem Turn.reverse (t : Turn n A B x y) (hm : Marks g B)
    (h : Move n c 1 f g) (hf : ¬bin n ∣ f) : Marks f A := by
  have hw := (hm.width_eq t.prim).trans t.output
  have hp := t.positive
  have hg := hm.1.independent t.prim (by omega)
  have hs := hm.1.move t.prim h.symm hg hf
  have hr := h.parts_right hs t.prim hf hg
  have hl := h.parts_left hs t.prim hg
  rw [hm.2,t.right] at hr
  rw [hm.2] at hl
  have hb : largest (parts (-n) f) ≤ complement n f (parts n f) := by
    have hh := hs.side_bound t.prim hf
    unfold complement
    omega
  have ht := congrArg largest hr
  rw [top_attach t.opposite,top_attach hb] at ht
  have hy := hs.complement_eq t.prim hf
  rw [h.width_eq,hw,← ht] at hy
  have hx : largest (parts n f) = x := by omega
  refine ⟨hs,?_⟩
  intro m
  by_cases hl' : m = n
  · subst m; rw [t.left,hl,← hx,attach_rest (parts_pos n f)]
  by_cases hr' : m = -n
  · subst m
    rw [← ht] at hr
    exact attach_injective y hr.symm
  rw [← t.other m hl' hr',← hm.2,h.parts_other hs t.prim hl' hr']

theorem Turn.iff (t : Turn n A B x y) : Orbit A ↔ Orbit B := by
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨c,g,h,hg⟩ := strict_exists t.prim hf.1.ne 1
    exact ⟨g,t.forward hf h hg⟩
  rintro ⟨g,hg⟩
  obtain ⟨c,f,h,hf⟩ := strict_exists t.prim hg.1.ne (-1)
  have hh := h.symm
  rw [neg_neg] at hh
  exact ⟨f,t.reverse hg hh hf⟩

def Away (n : V) (D : Tags) := D n = 0 ∧ D (-n) = 0

theorem Away.add (h : Away n A) (k : Away n B) : Away n (A+B) := by
  simp [Away,Finsupp.add_apply,h.1,h.2,k.1,k.2]

theorem away_flag (hd : det n m ≠ 0) (L : Multiset ℕ) : Away n (flag m L) := by
  have hl : m ≠ n := fun he => hd (by simp [he])
  have hr : m ≠ -n := fun he => hd (by simp [he])
  exact ⟨flag_other hl L,flag_other hr L⟩

theorem away_dot (hd : det n m ≠ 0) (x : ℕ) : Away n (dot m x) := by
  exact away_flag hd _

theorem Away.relabel (h : Away n D) (p : ℤ) : Away n (ZM.relabel (fan n p) D) := by
  have h₁ := relabel_apply (fan n p) D n
  have h₂ := relabel_apply (fan n p) D (-n)
  simpa only [Away,fan_apply,bend_fixed,bend_opposite,h.1,h.2] using And.intro h₁ h₂

theorem Turn.slots (hn : Prim n) (hD : Away n D) (hp : 0 < x+y)
    (hw : spread n D = (x:ℤ)+y) (hl : largest L ≤ x) (hr : largest R ≤ y) :
    Turn n (flag n (attachPart x L) + flag (-n) R + D)
      (flag n L + flag (-n) (attachPart y R) + relabel (fan n 1) D) x y := by
  refine ⟨hn,hp,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [hw]
  · simp [hw]
  · simp [flag_other (Ne.symm hn.ne_neg),hD.1,(hD.relabel 1).1]
  · simp [flag_other hn.ne_neg,hD.2,(hD.relabel 1).2]
  · simpa [flag_other (Ne.symm hn.ne_neg),(hD.relabel 1).1] using hl
  · simpa [flag_other hn.ne_neg,hD.2] using hr
  intro m hm hm'
  have h₁ : n ≠ bend n 1 m := fun he => hm ((fan n 1).injective (by simp [he.symm]))
  have h₂ : -n ≠ bend n 1 m := fun he => hm' ((fan n 1).injective (by simpa using he.symm))
  have he := relabel_apply (fan n 1) D m
  simp only [fan_apply] at he
  simp [flag_other h₁,flag_other h₂,flag_other (Ne.symm hm),flag_other (Ne.symm hm'),he]

theorem turn_empty (hn : Prim n) (hD : Away n D) (hp : 0 < x+y)
    (hw : spread n D = (x:ℤ)+y) (hl : largest L ≤ x) :
    Orbit (dot n x + flag n L + D) ↔
      Orbit (dot (-n) y + flag n L + relabel (fan n 1) D) := by
  have h := (Turn.slots hn hD hp hw hl (show largest 0 ≤ y by simp)).iff
  rw [flag_attach,flag_zero,add_zero,add_comm (flag n L)] at h
  exact h

theorem turn_single (hn : Prim n) (hD : Away n D) (hp : 0 < x+y)
    (hw : spread n D = (x:ℤ)+y) :
    Orbit (dot n x + D) ↔ Orbit (dot (-n) y + relabel (fan n 1) D) := by
  simpa using turn_empty hn hD hp hw (show largest 0 ≤ x by simp)

end MirrorPeriods.Triangles.ZM
