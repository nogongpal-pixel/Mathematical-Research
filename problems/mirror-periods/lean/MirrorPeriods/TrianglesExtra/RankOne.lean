module

public import MirrorPeriods.TrianglesExtra.Factors

/-!
# The rank one mutation rule in the original Laurent ring
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Triangles.ZM

/-- No localization or division operation on the ring is implicit here.
A negative exponent means divisibility with the displayed quotient. -/
def Signed (x : LP) (r : ℤ) (f g : LP) :=
  x^r.toNat * f = x^(-r).toNat * g

def lineFactor (n : V) (z : ℤ) (k : ℕ) := mon (z • tan n) * bin n^k

def RankOne (n : V) (c p z : ℤ) (k : ℕ) (f g : LP) : Prop :=
  ∀ j, Signed (lineFactor n z k) (c+p*j) (cut n j f) (cut n j g)

variable {z r : ℤ} {k : ℕ}

variable {n m u v : V} {f g : LP} {a b i j : ℤ} {h : LP} {p c d : ℤ} {q t : ℤ}

theorem scale_eq_iff (i j : ℕ) (h : (i:ℤ) - j = r) :
    Scale n r f g ↔ bin n^i * f = bin n^j * g := by
  exact ⟨fun hs => hs.eqAt i j h,fun he => ⟨i,j,h,he⟩⟩

theorem lineFactor_pow (i : ℕ) :
    lineFactor n z k ^ i = mon (((i:ℤ)*z) • tan n) * bin n^(k*i) := by
  rw [lineFactor,mul_pow,mon_pow,← pow_mul,mul_smul]

theorem signed_scale : Signed (lineFactor n z k) r f g ↔
    Scale n ((k:ℤ)*r) f (mon ((-z*r) • tan n) * g) := by
  have hi : (r.toNat:ℤ) - (-r).toNat = r := by
    omega
  have h₁ : ((k*r.toNat:ℕ):ℤ) - (k*(-r).toNat:ℕ) = (k:ℤ)*r := by
    rw [Nat.cast_mul,Nat.cast_mul,← mul_sub,hi]
  rw [scale_eq_iff _ _ h₁,Signed,lineFactor_pow,lineFactor_pow]
  have he : ((-r).toNat:ℤ)*z = (r.toNat:ℤ)*z + -z*r := by linear_combination -z * hi
  rw [he, add_smul, ← mon_mul,mul_assoc,mul_assoc,mul_assoc, mul_right_inj' (mon_ne _)]
  rw [mul_left_comm (bin n ^ (k*(-r).toNat))]

theorem rankOne_iff : RankOne n c p z k f g ↔
    Move n ((k:ℤ)*c) ((k:ℤ)*p) f (shifted n (-z*c) (-z*p) g) := by
  apply forall_congr'
  intro j
  rw [signed_scale,shifted_row,mul_add,mul_add,← mul_assoc,← mul_assoc]

theorem RankOne.symm (h : RankOne n c p z k f g) : RankOne n (-c) (-p) z k g f := by
  intro j
  rw [show -c + -p*j = -(c+p*j) by ring, Signed,neg_neg]
  exact (h j).symm

theorem Pieces.rankOne (hf : Pieces f) (hn : Prim n) (h : RankOne n c p z k f g) :
    Pieces g := by
  have hm := rankOne_iff.mp h.symm
  exact ((hf.basis _).translate _).move hn hm.symm

theorem rankOne_bin : RankOne n c p 0 1 f g ↔ Move n c p f g := by
  apply forall_congr'
  intro j
  rw [signed_scale]
  simp

theorem signed_mon : Signed (lineFactor n z 0) r f g ↔
    g = mon ((r*z) • tan n) * f := by
  rw [signed_scale,Nat.cast_zero,zero_mul]
  constructor
  · intro h
    have hh := congrArg (mon ((r*z) • tan n) * ·) h.of_zero
    rw [← mul_assoc,mon_mul,← add_smul,show r*z + -z*r = 0 by ring, zero_smul,mon_zero,one_mul] at hh
    exact hh.symm
  rintro rfl
  rw [← mul_assoc,mon_mul,← add_smul,show -z*r+r*z=0 by ring, zero_smul,mon_zero,one_mul]
  exact Scale.refl _ _

theorem first_shear (n : V) (f : LP) : RankOne n 0 1 1 0 f (shifted n 0 1 f) := by
  intro j
  rw [signed_mon,shifted_row,mul_one]

theorem second_shear (n : V) (r : ℤ) (f : LP) :
    RankOne n r (-1) 1 0 (shifted n 0 1 f) (mon (r • tan n)*f) := by
  intro j
  rw [signed_mon,shifted_row,cut_mul_mon,height_smul,height_tan,det_self,mul_zero,sub_zero]
  rw [← mul_assoc,mon_mul,← add_smul,show (r + -1*j)*1+(0+1*j)=r by ring]

theorem tangent_multiple (hu : u ≠ 0) : ∃ n, Prim n ∧ ∃ r : ℤ, u = r • tan n := by
  obtain ⟨r,m,_,hm,he⟩ := primitive_scale hu
  exact ⟨-tan m,hm.tangent.neg,r,by simpa using he⟩

theorem Scale.conjugate (s : Scale n c f g) {e : V ≃+ V} (h : e (tan n) = tan m) :
    Scale m c (change e f) (change e g) := by
  have hb : change e (bin n) = bin m := by rw [bin,map_add,map_one,change_mon,h,bin]
  obtain ⟨i,j,he,hs⟩ := s
  refine ⟨i,j,he,?_⟩
  have ht := congrArg (change e) hs
  simpa only [map_mul,map_pow,hb] using ht

theorem Move.conjugate (s : Move n c p f g) (hn : Prim n) (hp : p ≠ 0) (e : V ≃+ V) :
    ∃ m q, Prim m ∧ q ≠ 0 ∧ Move m c q (change e f) (change e g) := by
  rcases tan_image e hn with h|h
  · refine ⟨_,p,hn.lift e,hp,?_⟩
    intro j
    rw [← change_cut,← change_cut]
    exact (s j).conjugate h
  refine ⟨_,-p,(hn.lift e).neg,neg_ne_zero.mpr hp,?_⟩
  intro j
  rw [cut_neg,cut_neg,← change_cut,← change_cut,neg_mul,← mul_neg]
  exact (s (-j)).conjugate (by rwa [tan_neg])

end MirrorPeriods.Triangles.ZM
