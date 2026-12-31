module

public import MirrorPeriods.TrianglesExtra.Polygon

/-!
# Integer endpoints on all intermediate slices, including empty fibers
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Triangles.ZM

def Window (n : V) (f : LP) (u : V) (a b : ℤ) : Prop :=
  (∀ i, Lower n f u i ↔ a ≤ i) ∧ (∀ i, Upper n f u i ↔ i ≤ b)

def fiber (n : V) (f : LP) (j : ℤ) := (poly f).filter (fun u => height n u = j)

def spanRows (n : V) (f : LP) := Icc (H n f) (-H (-n) f)

variable {n m u v : V} {f g : LP} {a b i j : ℤ} {h : LP} {p c d : ℤ} {q t : ℤ}

theorem tangent_normal (hn : Prim n) : ∃ m, Prim m ∧ det m n = 1 := by
  obtain ⟨v,hv⟩ := hn
  have hv' : height v n = 1 := by rwa [height_comm]
  exact ⟨tan v,(show Prim v from ⟨n,hv'⟩).tangent,by rw [tan_det,hv']⟩

theorem lower_bdd (hn : Prim n) (f : LP) (u : V) :
    ∃ b, ∀ i, Lower n f u i → b ≤ i := by
  obtain ⟨m,hm,hd⟩ := tangent_normal hn
  refine ⟨H m f - height m u,?_⟩
  intro i hi
  have hs := hi m hm (by omega)
  rw [hd,mul_one] at hs
  omega

theorem upper_bdd (hn : Prim n) (f : LP) (u : V) :
    ∃ b, ∀ i, Upper n f u i → i ≤ b := by
  obtain ⟨m,hm,hd⟩ := tangent_normal hn
  refine ⟨height (-m) u - H (-m) f,?_⟩
  intro i hi
  have hs := hi _ hm.neg (by rw [neg_det,hd]; omega)
  rw [neg_det,hd,mul_neg,mul_one] at hs
  omega

theorem interpolate (hf : f ≠ 0) (hu : height n u ∈ spanRows n f) :
    ∃ (d : ℤ) (v : V), 0 < d ∧ height n v = d * height n u ∧
      ∀ m : V, d * H m f ≤ height m v := by
  rw [spanRows,mem_Icc] at hu
  obtain ⟨l,hl,he⟩ := H_mem n hf
  obtain ⟨r,hr,he'⟩ := H_mem (-n) hf
  rw [neg_height] at he'
  by_cases h : height n u = height n l
  · exact ⟨1,l,one_pos,by rw [one_mul,h],fun m => by rw [one_mul]; exact H_le m hl⟩
  let a := height n r - height n u
  let b := height n u - height n l
  have ha : 0 ≤ a := by unfold a; omega
  have hb : 0 < b := by unfold b; omega
  refine ⟨a+b, a • l + b • r, by omega,?_,?_⟩
  · rw [height_add,height_smul,height_smul]; unfold a b; ring
  intro m
  rw [height_add,height_smul,height_smul,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (H_le m hl) ha)
    (mul_le_mul_of_nonneg_left (H_le m hr) hb.le)

theorem no_gap (hn : Prim n) (hf : f ≠ 0) (hu : height n u ∈ spanRows n f) :
    ∃ k, Lower n f u (k+1) ∧ Upper n f u k := by
  obtain ⟨d,v,hd,hv,hh⟩ := interpolate hf hu
  obtain ⟨z,hz⟩ := hn.horizontal (show height n (v-d • u) = 0 by rw [height_sub,height_smul,hv,sub_self])
  have he : v = d • u + z • tan n := by rw [← hz,add_comm,sub_add_cancel]
  let k := z / d
  have lo : k*d ≤ z := (Int.le_ediv_iff_mul_le hd).mp le_rfl
  have hi : z < (k+1)*d := (Int.ediv_lt_iff_lt_mul hd).mp (by unfold k; omega)
  rw [he] at hh
  refine ⟨k,?_,?_⟩
  · intro m _ hm
    specialize hh m
    rw [height_add,height_smul,height_smul,height_tan] at hh
    apply le_of_mul_le_mul_left _ hd
    linarith only [hh,mul_le_mul_of_nonneg_right hi.le hm]
  intro m _ hm
  specialize hh m
  rw [height_add,height_smul,height_smul,height_tan] at hh
  apply le_of_mul_le_mul_left _ hd
  linarith only [hh,mul_le_mul_of_nonpos_right lo hm]

theorem window_exists (hn : Prim n) (hf : f ≠ 0) (hu : height n u ∈ spanRows n f) :
    ∃ a b : ℤ, Window n f u a b := by
  obtain ⟨k,hk,hk'⟩ := no_gap hn hf hu
  obtain ⟨a,ha,hl⟩ := Int.exists_least_of_bdd (lower_bdd hn f u) ⟨_,hk⟩
  obtain ⟨b,hb,hr⟩ := Int.exists_greatest_of_bdd (upper_bdd hn f u) ⟨_,hk'⟩
  exact ⟨a,b,fun i => ⟨hl i,ha.mono⟩,fun i => ⟨hr i,hb.mono⟩⟩

theorem Window.bound (hw : Window n f u a b) (hn : Prim n) (hf : f ≠ 0)
    (hu : height n u ∈ spanRows n f) : a ≤ b+1 := by
  obtain ⟨k,hk,hk'⟩ := no_gap hn hf hu
  have ha := (hw.1 _).mp hk
  have hb := (hw.2 _).mp hk'
  omega

theorem Window.move (hw : Window n f u a b) (hn : Prim n) (hf : f ≠ 0)
    (h : Move n c p f g) : Window n g u a (b + (c+p*height n u)) := by
  constructor
  · intro i; rw [h.lower hn hf,hw.1]
  intro i
  rw [h.upper hn hf,hw.2]
  omega

theorem Window.card (hw : Window n f u a b) (hn : Prim n) (hf : f ≠ 0)
    (hu : height n u ∈ spanRows n f) :
    ((fiber n f (height n u)).card : ℤ) = b + 1 - a := by
  rw [← Int.card_Icc_of_le a b (hw.bound hn hf hu)]
  congr 1
  symm
  apply Finset.card_bij (fun i _ => u + i • tan n)
  · intro i hi
    rw [fiber,mem_filter,mem_poly,inside_line,hw.1,hw.2]
    exact ⟨mem_Icc.mp hi,by rw [height_add,height_smul,height_tan,det_self,mul_zero,add_zero]⟩
  · intro i _ j _ he; exact smul_inj hn.tangent.ne (add_left_cancel he)
  intro v hv
  rw [fiber,mem_filter,mem_poly] at hv
  obtain ⟨i,hi⟩ := hn.horizontal (show height n (v-u) = 0 by rw [height_sub,hv.2,sub_self])
  have he : u + i • tan n = v := by rw [← hi,add_comm,sub_add_cancel]
  refine ⟨i,?_,he⟩
  rw [mem_Icc,← hw.1,← hw.2,← inside_line,he]
  exact hv.1

theorem Move.spanRows_eq (h : Move n c p f g) : spanRows n g = spanRows n f := by
  rw [spanRows,spanRows,h.height_eq,h.top_eq]

theorem Move.card_fiber (h : Move n c p f g) (hn : Prim n) (hf : f ≠ 0)
    (hj : j ∈ spanRows n f) : ((fiber n g j).card : ℤ) = (fiber n f j).card + (c+p*j) := by
  obtain ⟨u,hu⟩ := show ∃ u, height n u = j from by
    obtain ⟨v,hv⟩ := hn
    exact ⟨j • v,by rw [height_smul,hv,mul_one]⟩
  subst j
  obtain ⟨a,b,hw⟩ := window_exists hn hf hj
  rw [hw.card hn hf hj,(hw.move hn hf h).card hn (h.ne hf) (by rwa [h.spanRows_eq])]
  ring

theorem poly_fibers (hn : Prim n) (f : LP) :
    ((poly f).card:ℤ) = ∑ j ∈ spanRows n f, ((fiber n f j).card:ℤ) := by
  have hm : Set.MapsTo (height n) (poly f : Set V) (spanRows n f) := fun _ hu =>
    mem_Icc.mpr ((mem_poly.mp hu).bounds hn)
  rw [card_eq_sum_card_fiberwise hm,Nat.cast_sum]
  rfl

theorem Move.card_poly (h : Move n c p f g) (hn : Prim n) (hf : f ≠ 0) :
    ((poly g).card:ℤ) = (poly f).card + ∑ j ∈ spanRows n f, (c+p*j) := by
  rw [poly_fibers hn,poly_fibers hn,h.spanRows_eq,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ hj => h.card_fiber hn hf hj

end MirrorPeriods.Triangles.ZM
