module

public import MirrorPeriods.TrianglesExtra.FrameMoves

/-!
# Transport of the two quadratic statistics on the oriented profiles
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Triangles.ZM

/-- At zero this counts twice the weight. At one it includes the heights. -/
def cost (r a : ℤ) (L : Multiset ℕ) : ℤ := squares L + (r*a + (1-r))*L.sum

def total (r : ℤ) (f : LP) (S : Finset V) :=
  ∑ m ∈ S, cost r (H m f) (parts m f)

variable {r : ℤ} {S T : Finset V}

variable {n m u v : V} {f g : LP} {a b i j : ℤ} {h : LP} {p c d : ℤ} {q t : ℤ}

theorem Frame.total_eq (h : Frame f S) (h' : Frame f T) (r : ℤ) :
    total r f S = total r f T := by
  exact h.sum_eq h' (fun m => cost r (H m f)) (by simp [cost])

theorem total_bin (hn : Prim n) (r : ℤ) : total r (bin n) {n,-n} = 4-2*r := by
  rw [total,sum_pair hn.ne_neg,parts_bin hn,parts_bin hn]
  simp [H_bin,cost,squares]
  ring

theorem Frame.total_translate (h : Frame f S) (hf : StrictPath f) (u : V) (r : ℤ) :
    total r (mon u*f) S = total r f S := by
  apply Eq.trans (b := total r f S + r * ∑ m ∈ S, height m u * ((parts m f).sum:ℤ))
  · rw [total,total,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro m _
    rw [hf.parts_translation,H_translation _ _ hf.ne,cost,cost]
    ring
  rw [h.balance hf,mul_zero,add_zero]

theorem total_change (hf : StrictPath f) (e : V ≃+ V) (r : ℤ) (S : Finset V) :
    total r (change e f) (S.map (normalEquiv e).toEmbedding) = total r f S := by
  rw [total,total,sum_map]
  apply sum_congr rfl
  intro m _
  change cost r (H (liftNormal e m) _) (parts (liftNormal e m) _) = _
  rw [hf.parts_change,change_H]

theorem cost_attach (r a : ℤ) (x : ℕ) (L : Multiset ℕ) :
    cost r a (attachPart x L) = cost r a L + ((x:ℤ)^2 + (r*a + (1-r))*x) := by
  rw [cost,cost,square_attach,sum_attach,Nat.cast_add]
  ring

theorem cost_remove (r a : ℤ) {L : Multiset ℕ} (hl : Positive L) :
    cost r a (rest L) = cost r a L - ((largest L:ℤ)^2 + (r*a + (1-r))*largest L) := by
  have h := cost_attach r a (largest L) (rest L)
  rw [attach_rest hl] at h
  omega

theorem Move.total_local (h : Move n c 1 f g) (hf : StrictPath f) (hn : Prim n)
    (hs : ¬bin n ∣ f) (ht : ¬bin n ∣ g) (r : ℤ) (m : V) :
    let x : ℤ := largest (parts n f)
    let y := width n f - x
    cost r (H (bend n 1 m) g) (parts (bend n 1 m) g) =
      cost r (H m f) (parts m f) + r*c*(min (det m n) 0 * (parts m f).sum) -
        (if m = n then x^2 + (r*H n f + (1-r))*x else 0) +
        (if m = -n then y^2 + (r*H (-n) f + (1-r))*y else 0) := by
  dsimp only
  by_cases hm : m = n
  · subst m
    rw [bend_fixed,← h.height_eq,h.parts_left hf hn ht,cost_remove _ _ (parts_pos _ _)]
    simp [hn.ne_neg]
  by_cases hm' : m = -n
  · subst m
    rw [bend_opposite,← h.top_eq,h.parts_right hf hn hs ht,cost_attach,hf.complement_eq hn hs]
    simp [hm]
  rw [h.parts_other hf hn hm hm',ite_eq_right hm,ite_eq_right hm',sub_zero,add_zero]
  by_cases hmp : Prim m
  · rw [h.bent_H hn hmp hf.ne,cost,cost]; ring
  simp [cost,parts_eq_zero hmp]

theorem row_sum (n : V) (f : LP) (c : ℤ) :
    2 * (∑ j ∈ spanRows n f, (c+j)) = (width n f + 1) * (2*c + H n f - H (-n) f) := by
  let w := H n f - H (-n) f
  have hi (j : ℤ) (hj : j ∈ spanRows n f) : w-j ∈ spanRows n f := by
    rw [spanRows,mem_Icc] at *
    unfold w
    omega
  have he : ∑ j ∈ spanRows n f, (c+j) = ∑ j ∈ spanRows n f, (c+(w-j)) := by
    apply sum_bij' (fun j _ => w-j) (fun j _ => w-j) hi hi
    all_goals intros; omega
  rw [two_mul]
  conv_lhs => rhs; rw [he]
  rw [← sum_add_distrib]
  apply Eq.trans (b := ∑ _j ∈ spanRows n f, (2*c+H n f-H (-n) f))
  · apply sum_congr rfl; intro j _; unfold w; ring
  rw [sum_const,nsmul_eq_mul,spanRows,Int.card_Icc_of_le _ _ (by have h := width_nonneg n f; unfold width at h; omega),width]
  ring

theorem Move.total (h : Move n c 1 f g) (hf : StrictPath f) (hn : Prim n)
    (hs : ¬bin n ∣ f) (ht : ¬bin n ∣ g) (hS : Frame f S) (hl : n ∈ S) (hr : -n ∈ S) (r : ℤ) :
    ZM.total r g (S.map (fan n 1).toEmbedding) = ZM.total r f S +
      2*(1-r)*(((poly g).card : ℤ) - (poly f).card) := by
  rw [ZM.total,sum_map]
  change ∑ m ∈ S, cost r (H (bend n 1 m) g) (parts (bend n 1 m) g) = _
  simp_rw [h.total_local hf hn hs ht r]
  rw [sum_add_distrib,sum_sub_distrib,sum_add_distrib,sum_ite_eq',sum_ite_eq',ite_eq_left hl,ite_eq_left hr,
    ← mul_sum,hS.min_sum hf hn,h.card_poly hn hf.ne,add_sub_cancel_left]
  rw [show (∑ j ∈ spanRows n f, (c + (1:ℤ)*j)) = ∑ j ∈ spanRows n f, (c+j) by simp]
  rw [show 2*(1-r) = (1-r)*2 by ring,mul_assoc (1-r),row_sum,h.strict_constant hf hn ht,width,ZM.total]
  ring

theorem StrictPath.total (hf : StrictPath f) (hS : Frame f S) (r : ℤ) :
    ZM.total r f S = 2*r + 2*(1-r)*(poly f).card := by
  induction hf generalizing S
  case start hn =>
    rw [hS.total_eq (frame_bin hn),total_bin hn,card_bin hn]
    norm_num
    ring
  case translate hf u ih =>
    obtain ⟨T,hT⟩ := hf.frame
    rw [hS.total_eq (hT.translate hf u),hT.total_translate hf,ih hT,poly_translation _ hf.ne]
  case linear hf e ih =>
    obtain ⟨T,hT⟩ := hf.frame
    rw [hS.total_eq (hT.change hf e),total_change hf,ih hT,poly_change]
  case step n _ _ _ hf hn h hs ht ih =>
    obtain ⟨T,hT⟩ := hf.frame
    have hu : Frame _ (insert n (insert (-n) T)) := hT.extend (by intro x hx; simp [hx])
    rw [hS.total_eq (hu.move h hf hn (by simp) (by simp)),h.total hf hn hs ht hu (by simp) (by simp),ih hu]
    ring

theorem StrictPath.energy (hf : StrictPath f) (hS : Frame f S) :
    ∑ m ∈ S, (squares (parts m f) + H m f * (parts m f).sum) = 2 := by
  simpa [ZM.total,cost] using hf.total hS 1

theorem StrictPath.weights (hf : StrictPath f) (hS : Frame f S) :
    ∑ m ∈ S, (squares (parts m f) + ((parts m f).sum:ℤ)) = 2*(poly f).card := by
  simpa [ZM.total,cost] using hf.total hS 0

end MirrorPeriods.Triangles.ZM
