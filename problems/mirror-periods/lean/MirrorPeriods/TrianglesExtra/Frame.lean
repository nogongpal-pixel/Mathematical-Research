module

public import MirrorPeriods.TrianglesExtra.Crossing

/-!
# The width and balance formulas from the primitive boundary partitions
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Triangles.ZM

/-- Any finite set containing the nonempty profiles. Empty slots are allowed. -/
def Frame (f : LP) (S : Finset V) := ∀ m, m ∉ S → parts m f = 0

def extent (n m : V) (L : Multiset ℕ) : ℤ := max (det n m) 0 * L.sum

variable {S T : Finset V}

variable {n m u v : V} {f g : LP} {a b i j : ℤ} {h : LP} {p c d : ℤ} {q t : ℤ}

theorem Frame.extend (h : Frame f S) (ht : S ⊆ T) : Frame f T := by
  exact fun m hm => h m (fun hh => hm (ht hh))

theorem Frame.contains (h : Frame f S) (hm : parts m f ≠ 0) : m ∈ S := by
  exact Classical.byContradiction fun hs => hm (h m hs)

theorem Frame.sum_eq (h : Frame f S) (h' : Frame f T) (F : V → Multiset ℕ → ℤ)
    (hz : ∀ m, F m 0 = 0) : ∑ m ∈ S, F m (parts m f) = ∑ m ∈ T, F m (parts m f) := by
  apply Eq.trans (b := ∑ m ∈ S ∪ T, F m (parts m f))
  · exact sum_subset subset_union_left fun m _ hm => by rw [h m hm,hz]
  exact (sum_subset subset_union_right fun m _ hm => by rw [h' m hm,hz]).symm

theorem StrictPath.face_width (hf : StrictPath f) (hm : Prim m) (n : V) :
    width n (face m f) = ((parts m f).sum:ℤ)*|det n m| := by
  exact Strip.width_eq (hf.edge hm) n

theorem Frame.crossing (h : Frame f S) (hf : StrictPath f) (hm : Prim m)
    (he : crosses n m f j) : m ∈ S := by
  apply h.contains
  intro hh
  have hz := gap_size n (face m f)
  rw [hf.face_width hm,hh,Multiset.sum_zero,Nat.cast_zero,zero_mul] at hz
  have hp := card_pos.mpr (show (spanGaps n (face m f)).Nonempty from ⟨_,he⟩)
  omega

theorem Frame.width_eq (h : Frame f S) (hf : StrictPath f) (hn : Prim n) :
    width n f = ∑ m ∈ S, extent n m (parts m f) := by
  classical
  let T := S.filter (fun m => Prim m ∧ 0 < det n m)
  let I := fun m => spanGaps n (face m f)
  have hi {m : V} (hm : m ∈ T) : Prim m ∧ 0 < det n m := (mem_filter.mp hm).2
  have hp : (T : Set V).PairwiseDisjoint I := by
    intro m hm k hk hmk
    apply disjoint_left.mpr
    intro j hj hj'
    exact hmk (crossing_unique hf.ne (hi hm).1 (hi hk).1 (hi hm).2 (hi hk).2 hj hj')
  have he : spanGaps n f = T.biUnion I := by
    ext j
    rw [mem_biUnion]
    constructor
    · intro hj
      obtain ⟨m,hm,hd,hh⟩ := crossing_exists hn hf.ne hj
      exact ⟨m,mem_filter.mpr ⟨h.crossing hf hm hh,hm,hd⟩,hh⟩
    rintro ⟨m,_,hj⟩
    exact gap_subset hf.ne n m hj
  rw [← gap_size,he,card_biUnion hp,Nat.cast_sum]
  apply Eq.trans (b := ∑ m ∈ T, extent n m (parts m f))
  · apply sum_congr rfl
    intro m hm
    obtain ⟨h₁,h₂⟩ := hi hm
    rw [show I m = _ from rfl,gap_size,hf.face_width h₁,abs_of_pos h₂,extent,max_eq_left h₂.le,mul_comm]
  apply sum_filter_of_ne
  intro m _ hm
  by_cases hm' : Prim m
  · exact ⟨hm',lt_of_not_ge fun hd => hm (by rw [extent,max_eq_right hd,zero_mul])⟩
  exact (hm (by simp [extent,parts_eq_zero hm'])).elim

theorem width_neg (n : V) (f : LP) : width (-n) f = width n f := by
  rw [width,width,neg_neg]
  omega

theorem Frame.det_balance (h : Frame f S) (hf : StrictPath f) (hn : Prim n) :
    ∑ m ∈ S, det n m * ((parts m f).sum:ℤ) = 0 := by
  have he := width_neg n f
  rw [h.width_eq hf hn.neg,h.width_eq hf hn] at he
  rw [← sub_eq_zero.mpr he.symm,← sum_sub_distrib]
  apply sum_congr rfl
  intro m _
  rw [extent,extent,neg_det,← sub_mul,show max (det n m) 0 - max (-det n m) 0 = det n m by omega]

theorem Frame.balance (h : Frame f S) (hf : StrictPath f) (u : V) :
    ∑ m ∈ S, height m u * ((parts m f).sum:ℤ) = 0 := by
  by_cases hu : u = 0
  · simp [hu]
  obtain ⟨r,k,_,hk,rfl⟩ := primitive_scale hu
  have he := h.det_balance hf hk.tangent
  simp only [tan_det] at he
  simp only [height_smul,height_comm k,mul_assoc,← mul_sum]
  rw [he,mul_zero]

theorem Frame.min_sum (h : Frame f S) (hf : StrictPath f) (hn : Prim n) :
    ∑ m ∈ S, min (det m n) 0 * ((parts m f).sum:ℤ) = -width n f := by
  rw [h.width_eq hf hn,← sum_neg_distrib]
  apply sum_congr rfl
  intro m _
  rw [extent,det_flip n m,← neg_mul,show min (det m n) 0 = -max (-det m n) 0 by omega]

end MirrorPeriods.Triangles.ZM
