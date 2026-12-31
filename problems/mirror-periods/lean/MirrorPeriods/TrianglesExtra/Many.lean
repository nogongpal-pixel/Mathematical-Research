module

public import MirrorPeriods.TrianglesExtra.Turns

/-!
# Reversing a whole block of parts at one normal
-/

@[expose] public section
noncomputable section
open Multiset
namespace MirrorPeriods.Triangles.ZM

/-- Partwise complements, omitting zeros. -/
def flips (w : ℕ) (L : Multiset ℕ) : Multiset ℕ :=
  (L.map (fun x => w-x)).filter (fun x => 0 < x)

variable {w : ℕ}

variable {n m u v : V} {f g h : LP} {a b k l x y : ℕ} {L R : Multiset ℕ} {c p : ℤ}
variable {A B D : Tags}

@[simp] theorem flips_zero (w : ℕ) : flips w 0 = 0 := by
  simp [flips]

theorem flips_cons (w x : ℕ) (L : Multiset ℕ) :
    flips w (x ::ₘ L) = attachPart (w-x) (flips w L) := by
  rw [flips,map_cons,filter_cons,attachPart,flips]
  rcases Nat.eq_zero_or_pos (w-x) with h|h
  · simp [h]
  simp [h,h.ne']

theorem flips_add (w : ℕ) (L R : Multiset ℕ) : flips w (L+R) = flips w L + flips w R := by
  rw [flips,map_add,filter_add]; rfl

theorem flips_map (h : largest L < w) : flips w L = L.map (fun x => w-x) := by
  apply filter_eq_self.mpr
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
  exact Nat.sub_pos_of_lt ((le_largest hy).trans_lt h)

theorem flips_pos (w : ℕ) (L : Multiset ℕ) : Positive (flips w L) := by
  intro x hx
  exact (mem_filter.mp hx).2

theorem flips_lt (hw : 0 < w) (hl : Positive L) : largest (flips w L) < w := by
  suffices h : largest (flips w L) ≤ w-1 by omega
  apply largest_le.mpr
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_map.mp (mem_filter.mp hx).1
  have := hl _ hy
  omega

theorem flips_card (h : largest L < w) : (flips w L).card = L.card := by
  rw [flips_map h,card_map]

theorem flips_flip (hl : Positive L) (h : largest L < w) : flips w (flips w L) = L := by
  rw [flips_map (flips_lt (by omega) hl),flips_map h,map_map]
  refine (map_congr rfl ?_).trans (map_id _)
  intro x hx
  have := le_largest hx
  simp only [Function.comp_apply,id_eq]
  omega

theorem flips_sum (h : largest L ≤ w) : (flips w L).sum + L.sum = w * L.card := by
  induction L using Multiset.induction_on
  · simp
  case cons x L ih =>
    rw [largest_cons] at h
    specialize ih (by omega)
    rw [flips_cons,sum_attach,sum_cons,card_cons,Nat.mul_succ]
    omega

theorem bend_add (n m : V) (p q : ℤ) : bend n p (bend n q m) = bend n (p+q) m := by
  rw [bend_formula n _ p,det_flip n (bend _ _ _),bend_det,← det_flip,bend_formula,bend_formula,add_mul,add_smul,add_assoc,add_comm ((q*_) • n)]

theorem relabel_add (n : V) (p q : ℤ) (D : Tags) :
    relabel (fan n p) (relabel (fan n q) D) = relabel (fan n (p+q)) D := by
  apply Finsupp.ext
  intro m
  obtain ⟨m,rfl⟩ := (fan n (p+q)).surjective m
  rw [relabel_apply,fan_apply,← bend_add]
  exact (relabel_apply (fan n p) _ (fan n q m)).trans (relabel_apply (fan n q) _ m)

@[simp] theorem relabel_zero (n : V) (D : Tags) : relabel (fan n 0) D = D := by
  apply Finsupp.ext
  intro m
  simpa [bend_formula] using relabel_apply (fan n 0) D m

theorem attach_add (x : ℕ) (L R : Multiset ℕ) : attachPart x L + R = attachPart x (L+R) := by
  unfold attachPart
  split <;> simp

theorem turn_all (hn : Prim n) (hD : Away n D) (hp : 0 < w) (hw : spread n D = (w:ℤ))
    (hl : Positive L) (hr : largest L + largest R ≤ w) :
    Orbit (flag n L + flag (-n) R + D) ↔
      Orbit (flag (-n) (flips w L + R) + relabel (fan n L.card) D) := by
  induction L using Multiset.strongInductionOn generalizing R D
  case _ L ih =>
    by_cases h : L = 0
    · simp [h]
    have hs : rest L < L := erase_lt.mpr (largest_mem (hl.sum_pos h))
    let y := w - largest L
    have he : largest L + y = w := by unfold y; omega
    have h₁ := Turn.slots (x := largest L) (y := y) hn hD (by omega)
      (by omega) (rest_top L) (show largest R ≤ y by omega)
    rw [attach_rest hl] at h₁
    have hb := rest_top L
    have ht : largest (attachPart y R) = y := top_attach (by omega)
    have h₂ := ih _ hs (hD.relabel 1) (by rw [spread_fan,hw]) (rest_pos hl)
      (show largest (rest L) + largest (attachPart y R) ≤ w by omega)
    rw [h₁.iff,h₂,relabel_add,← Nat.cast_succ,Nat.succ_eq_add_one,rest_card hl h]
    have hz : L = largest L ::ₘ rest L := (cons_erase (largest_mem (hl.sum_pos h))).symm
    have hq : flips w L = attachPart y (flips w (rest L)) := (congrArg (flips w) hz).trans (flips_cons _ _ _)
    rw [hq,attach_add,add_comm (flips w (rest L)),attach_add,add_comm R]

theorem turn_block (hn : Prim n) (hD : Away n D) (hp : 0 < w) (hw : spread n D = (w:ℤ))
    (hl : Positive L) (hr : largest L ≤ w) :
    Orbit (flag n L + D) ↔
      Orbit (flag (-n) (flips w L) + relabel (fan n L.card) D) := by
  simpa using turn_all hn hD hp hw hl (R := 0) (by simpa)

theorem flips_replicate (w r : ℕ) : flips w (replicate r w) = 0 := by
  induction r
  · simp
  case succ i ih =>
  rw [replicate_succ,flips_cons,ih]
  simp [attachPart]

theorem turn_repeat (hn : Prim n) (hD : Away n D) (hp : 0 < w) (hw : spread n D = (w:ℤ))
    (k : ℕ) : Orbit (flag n (replicate k w) + D) ↔ Orbit (relabel (fan n k) D) := by
  have hl : Positive (replicate k w) := fun i hi => (mem_replicate.mp hi).2.symm ▸ hp
  have hr : largest (replicate k w) ≤ w := largest_le.mpr fun _ hi => (mem_replicate.mp hi).2.le
  simpa [flips_replicate] using turn_block hn hD hp hw hl hr

end MirrorPeriods.Triangles.ZM
