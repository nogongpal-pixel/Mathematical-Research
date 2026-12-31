module

public import MirrorPeriods.Triangles.Parts

/-!
# Two deficits near the diagonal
-/

@[expose] public section
namespace MirrorPeriods.Triangles

/-- If the residual is nonzero, weight cannot concentrate too far
above the midpoint. The threshold is tight in the second application. -/
theorem small_excess {s k A : ℤ} (hs : 1 ≤ s) (ha : k^2+2 ≤ A)
    (h : s*(A-2*s) < k^2) : A-2*s ≤ 1 := by
  by_contra! hg
  have ht : 2 ≤ A-2*s := by omega
  have hs' : 2*s < k^2 := by nlinarith
  nlinarith only [h, mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hs'.le),
    mul_le_mul_of_nonneg_left ha (show 0 ≤ s by omega)]

/-- The constraints that remain when neither extremal case occurs. -/
structure Interior (a k x y U V : ℤ) : Prop where
  pos : 1 ≤ k
  large : k^2+2*k+2 ≤ a
  first : x < a
  second : y < a
  joint : x+y ≤ a+k
  energy : U+V = a*(a+k)+1
  cap₁ : U ≤ a*x
  cap₂ : V ≤ (a+k)*y
  quad₁ : U ≤ x^2+(a-x)^2
  quad₂ : V ≤ y^2+(a+k-y)^2

variable {a k x y U V : ℤ}

theorem Interior.above (h : Interior a k x y U V) :
    2*x-a ≤ k+1 ∧ 2*y-(a+k) ≤ k+1 := by
  have ha : 0 ≤ a := by nlinarith [h.large,h.pos]
  have hb : 0 ≤ a+k := by linarith [h.pos]
  have hs : (a-x)*(a-k-2*(a-x)) < k^2 := by
    nlinarith only [h.energy,h.quad₁,h.cap₂,mul_le_mul_of_nonneg_left h.joint hb]
  have hd : (a-y)*(a-2*k-2*(a-y)) < k^2 := by
    nlinarith only [h.energy,h.quad₂,h.cap₁,mul_le_mul_of_nonneg_left h.joint ha]
  have hu := small_excess (by linarith [h.first]) (by linarith [h.large,h.pos]) hs
  have hv := small_excess (by linarith [h.second]) (by linarith [h.large]) hd
  constructor <;> linarith

private theorem no_dip {A B u v : ℤ} (hk : 1 ≤ k) (ha : k^2+2*k+2 ≤ A)
    (hb : 0 ≤ B) (hv : v ≤ k+1) (h₁ : 2 ≤ A*u+B*v+k^2)
    (h₂ : 2 ≤ A*u+v^2+k^2)
    (gap : u < 0 → 2 ≤ k^2+u^2+v^2-2*(A-u-2)) : 0 ≤ u := by
  by_contra! hu
  have ha' : 0 ≤ A := by nlinarith
  have huv : u ≤ -1 := by omega
  have hv' : 0 ≤ v := by
    by_contra! h
    nlinarith only [ha,hk,h₁,mul_nonpos_of_nonneg_of_nonpos hb h.le,
      mul_le_mul_of_nonneg_left huv ha']
  have hv2 := pow_le_pow_left₀ hv' hv 2
  have he : u = -1 := by
    by_contra hn
    nlinarith only [ha,hk,h₂,hv2,mul_le_mul_of_nonneg_left (show u ≤ -2 by omega) ha']
  nlinarith only [ha, hk, gap hu, hv2, congrArg (· ^ 2) he, he]

def gap (A x U : ℤ) : Prop := U ≤ x^2+(A-x)^2 - 2*(A-x-1)

theorem Interior.below (h : Interior a k x y U V)
    (g₁ : 2*x-a < 0 → gap a x U)
    (g₂ : 2*y-(a+k) < 0 → gap (a+k) y V) :
    0 ≤ 2*x-a ∧ 0 ≤ 2*y-(a+k) := by
  have ha : 0 ≤ a := by nlinarith [h.pos,h.large]
  have hb : 0 ≤ a+k := by linarith [h.pos]
  constructor
  · refine no_dip h.pos h.large hb h.above.2 ?_ ?_ ?_
    · nlinarith only [h.energy,h.cap₁,h.cap₂]
    · nlinarith only [h.energy,h.cap₁,h.quad₂]
    intro hn
    have hg := g₁ hn
    unfold gap at hg
    nlinarith only [h.energy,hg,h.quad₂]
  refine no_dip h.pos (show k^2+2*k+2 ≤ a+k by linarith [h.pos,h.large]) ha h.above.1 ?_ ?_ ?_
  · nlinarith only [h.energy,h.cap₁,h.cap₂]
  · nlinarith only [h.energy,h.cap₂,h.quad₁]
  intro hn
  have hg := g₂ hn
  unfold gap at hg
  nlinarith only [h.energy,hg,h.quad₁]

theorem Interior.tight (h : Interior a k x y U V)
    (g₁ : 2*x-a < 0 → gap a x U)
    (g₂ : 2*y-(a+k) < 0 → gap (a+k) y V) :
    ¬gap a x U ∧ ¬gap (a+k) y V := by
  obtain ⟨hu,hv⟩ := h.below g₁ g₂
  have hm : (2*x-a)+(2*y-(a+k)) ≤ k := by linarith [h.joint]
  have hs := pow_le_pow_left₀ (add_nonneg hu hv) hm 2
  have hsum : (2*x-a)^2 + (2*y-(a+k))^2 ≤ k^2 := by
    nlinarith only [hs,mul_nonneg hu hv]
  unfold gap
  constructor <;> intro hg
  · nlinarith only [h.large,h.pos,h.energy,h.quad₂,hg,hm,hv,hsum]
  nlinarith only [h.large,h.pos,h.energy,h.quad₁,hg,hm,hu,hsum]

theorem central {u v : ℤ} (hk : 1 ≤ k) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (he : k^2+u^2+v^2 = 2) : k = 1 ∧ u ≤ 1 ∧ v ≤ 1 := by
  refine ⟨?_,?_,?_⟩ <;> nlinarith [sq_nonneg u,sq_nonneg v]

end MirrorPeriods.Triangles
