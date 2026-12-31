module

public import MirrorPeriods.TrianglesExtra.Scale

/-!
# Laurent mutations as simultaneous signed scalings of all integral layers
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Triangles.ZM

/-- Mutation in the primitive height n with affine exponent c+p·j.
The definition uses equalities in the Laurent ring, also for negative powers. -/
def Move (n : V) (c p : ℤ) (f g : LP) : Prop :=
  ∀ j, Scale n (c+p*j) (cut n j f) (cut n j g)

def Jet (n : V) (p t : ℤ) (f : LP) : Prop :=
  ∀ j, Vanish n (t-p*j) (cut n j f)

variable {n m u v : V} {f g : LP} {a b i j : ℤ} {h : LP} {p c d : ℤ} {q t : ℤ}

theorem Move.unique {z : LP} (hf : Move n c p f g) (hz : Move n c p f z) : g = z := by
  exact cut_ext n fun j => (hf j).unique (hz j)

theorem Move.refl (n : V) (f : LP) : Move n 0 0 f f := by
  intro j
  simpa using Scale.refl n (cut n j f)

theorem Move.symm (hf : Move n c p f g) : Move n (-c) (-p) g f := by
  intro j
  rw [show -c + -p*j = -(c+p*j) by ring]
  exact (hf j).symm

theorem Move.trans (hf : Move n c p f g) (hg : Move n d q g h) :
    Move n (c+d) (p+q) f h := by
  intro j
  rw [show c+d+(p+q)*j = c+p*j+(d+q*j) by ring]
  exact (hf j).trans (hg j)

theorem Move.zero (n : V) (c p : ℤ) : Move n c p 0 0 := by
  intro j
  rw [map_zero]
  exact Scale.zero _ _

theorem Move.ne (h : Move n c p f g) (hf : f ≠ 0) : g ≠ 0 := by
  rintro rfl
  exact hf (h.symm.unique (Move.zero _ _ _))

theorem Move.rows (h : Move n c p f g) : slices n f = slices n g := by
  ext j
  simp only [mem_slices,ne_eq,(h j).zero_iff]

theorem Move.height_eq (h : Move n c p f g) : H n f = H n g := by
  simp [H,h.rows]

theorem Move.face_scale (h : Move n c p f g) :
    Scale n (c+p*H n f) (face n f) (face n g) := by
  rw [face,face,← h.height_eq]
  exact h _

theorem Move.top_eq (h : Move n c p f g) : H (-n) f = H (-n) g := by
  have hs : slices (-n) f = slices (-n) g := by
    ext j
    simp only [mem_slices,cut_neg,ne_eq,(h (-j)).zero_iff]
  simp [H,hs]

theorem Move.width_eq (h : Move n c p f g) : width n f = width n g := by
  rw [width,width,h.height_eq,h.top_eq]

theorem Move.mul (hf : Move n c p f g) {x y : LP} (hx : Move n d p x y) :
    Move n (c+d) p (f*x) (g*y) := by
  intro j
  rw [layer_mul,layer_mul,← hf.rows]
  apply Scale.sum
  intro i _
  rw [show c+d+p*j = c+p*i+(d+p*(j-i)) by ring]
  exact (hf i).mul (hx (j-i))

theorem Move.add (hf : Move n c p f g) {x y : LP} (hx : Move n c p x y) :
    Move n c p (f+x) (g+y) := by
  intro j
  rw [map_add,map_add]
  exact (hf j).add (hx j)

theorem Move.smul (hf : Move n c p f g) (t : ℂ) : Move n c p (t • f) (t • g) := by
  intro j
  rw [map_smul,map_smul]
  exact (hf j).smul t

theorem Move.sum {ι : Type*} {u v : ι → LP} {s : Finset ι}
    (hs : ∀ i ∈ s, Move n c p (u i) (v i)) : Move n c p (∑ i ∈ s, u i) (∑ i ∈ s, v i) := by
  intro j
  rw [map_sum,map_sum]
  exact Scale.sum fun i hi => hs i hi j

theorem Level.move (h : Level n j f) (hs : Scale n (c+p*j) f g) : Move n c p f g := by
  intro i
  by_cases hi : i = j
  · subst i; rwa [h.cut_eq,(hs.level h).cut_eq]
  rw [h.other hi,(hs.level h).other hi]
  exact Scale.zero _ _

theorem Scale.move (h : Scale n c f g) : Move n c 0 f g := by
  intro j
  simpa using h.layer j

theorem Move.mono (h : Move n c p f g) (hcd : c ≤ d) :
    Move n d p f (bin n^(d-c).toNat * g) := by
  have h₂ := (Scale.of_nonneg (sub_nonneg.mpr hcd) n g).move
  simpa only [add_sub_cancel,add_zero] using h.trans h₂

theorem Move.jet (hn : Prim n) (h : Move n c p f g) (q t : ℤ) :
    Jet n q (t+c) g ↔ Jet n (q+p) t f := by
  apply forall_congr'
  intro j
  rw [show t+c-q*j = t-(q+p)*j + (c+p*j) by ring]
  exact (h j).vanish hn _

theorem move_exists_iff (n : V) (c p : ℤ) (f : LP) :
    (∃ g, Move n c p f g) ↔ Jet n p (-c) f := by
  have he (j : ℤ) : (∃ g, Scale n (c+p*j) (cut n j f) g) ↔
      Vanish n (-c-p*j) (cut n j f) := by rw [scale_exists_iff,neg_add_rev,sub_eq_add_neg,add_comm]
  constructor
  · rintro ⟨g,hg⟩ j
    exact (he j).mp ⟨_,hg j⟩
  intro hj
  choose G hG using fun i => (he i).mpr (hj i)
  refine ⟨∑ j ∈ slices n f, G j,?_⟩
  conv_lhs => rw [split_rows n f]
  exact Move.sum fun j _ => (cut_level _ _ _).move (hG j)

theorem level_fixed (hl : Level n 0 f) (p : ℤ) : Move n 0 p f f := by
  exact hl.move (by simpa using Scale.refl n f)

theorem Move.pow (h : Move n c p f g) (k : ℕ) : Move n (k*c) p (f^k) (g^k) := by
  induction k with
  | zero => simpa using level_fixed (level_one n) p
  | succ k ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul h

theorem Move.compare {z : LP} (hg : Move n c p f g) (hz : Move n d p f z) :
    Scale n (d-c) g z := by
  rw [scale_iff_layers]
  intro j
  convert (hg j).symm.trans (hz j) using 1
  ring

theorem Move.one_mul (hf : Move n c p f g) (hx : Level n 0 h) :
    Move n c p (h*f) (h*g) := by
  simpa using (level_fixed hx p).mul hf

end MirrorPeriods.Triangles.ZM
