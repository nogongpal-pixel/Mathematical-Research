import MST87.Representation
namespace MST87
noncomputable section
namespace Seven
open Septic PowerSeries
abbrev tr3 := stretch 3 (by decide)
theorem piece_at (i : ℕ) : proj i (-eta) = piece i := proj_neg _ _
theorem piece_off (i : ℕ) (hi : nsqr i) (hl : i<7) : proj i (-eta) = 0 := by
  ext n
  rw [coeff_proj,map_neg,map_zero]
  split_ifs with hn
  · rw [e_support n (by unfold nsqr at *; omega),neg_zero]
  · rfl

theorem piece3_at (i j : ℕ) (hj : j<7) (hi : 3*j%7=i) :
    proj i (-eta3) = tr3 (proj j (-eta)) := by
  have e : -eta3 = tr3 (-eta) := by
    rw [tr3,eta,map_neg,map_mul,stretch_X,stretch_F _ _ _ (by decide)]
    rfl
  ext n
  rw [e,coeff_proj,tr3,coeff_stretch,coeff_stretch,coeff_proj]
  subst i
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> split_ifs <;> first | rfl | omega

namespace Params
variable {R : Type} [CommRing R] {f : PS →+* R} (p : Params f)
lemma ke : p.ev T.K = p.k^2 := rfl
lemma he : p.ev T.H = p.x * (p.k+p.x) * p.k^3 := rfl
lemma three (h : (4:R)=0) : (3:R) = -1 := by linear_combination h

theorem left (h : (4:R) = 0) : p.Repr (-eta) (f base) (p.ev T.K) T.A := by
  intro i hi
  rw [p.ke]
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [piece_at,piece_zero,pow_zero,mul_one]
    exact mul_comm _ _
  · rw [piece_at,p.pa]
    change _ = _ * p.k^2
    ring
  · rw [piece_at,p.pd]
    change _ = _ * p.k
    linear_combination p.k * f base * p.hk
  · rw [piece_off 3 (by unfold nsqr; decide) hi,map_zero,mul_zero]
    change _ = _ * ((0:ℕ):R)
    simp
  · rw [piece_at,p.pb]
    change _ = _ * (((3:ℕ):R) * p.ev T.V)
    rw [p.ve]
    push_cast
    rw [three h]
    linear_combination f base * p.scalar_properties.2.2.2.2.2.1
  · rw [piece_off 5 (by unfold nsqr; decide) hi,map_zero,mul_zero]
    change _ = _ * ((0:ℕ):R)
    simp
  · rw [piece_off 6 (by unfold nsqr; decide) hi,map_zero,mul_zero]
    change _ = _ * ((0:ℕ):R)
    simp

theorem right : p.Repr (-eta3) (f (tr3 base)) (p.ev T.H) T.B := by
  intro i hi
  rw [p.he]
  obtain ⟨_,_,_,_,hu,_,he,hf⟩ := p.scalar_properties
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [piece3_at _ 0 (by decide) rfl,piece_at,piece_zero,pow_zero,mul_one]
    exact mul_comm _ _
  · rw [piece3_at _ 5 (by decide) rfl,piece_off 5 (by unfold nsqr; decide) (by decide),
      map_zero,map_zero,mul_zero]
    change _ = _ * ((0:ℕ):R)
    simp
  · rw [piece3_at _ 3 (by decide) rfl,piece_off 3 (by unfold nsqr; decide) (by decide),
      map_zero,map_zero,mul_zero]
    change _ = _ * ((0:ℕ):R)
    simp
  · rw [piece3_at _ 1 (by decide) rfl,piece_at,tr3,p.pc]
    change _ = _ * ((p.k+p.x) * p.k^3)
    linear_combination (p.k+p.x)*p.k^3*f (tr3 base)*p.hx
  · rw [piece3_at _ 6 (by decide) rfl,piece_off 6 (by unfold nsqr; decide) (by decide),
      map_zero,map_zero,mul_zero]
    change _ = _ * ((0:ℕ):R)
    simp
  · rw [piece3_at _ 4 (by decide) rfl,piece_at,tr3,p.pf]
    change _ = _ * ((p.k+p.x)^2 * p.ev T.V * p.x)
    rw [p.ve]
    apply (p.ha.pow 2).mul_right_cancel
    linear_combination p.x*(p.k+p.x)*p.k^3*f (tr3 base)*hf -
      p.x*(p.k+p.x)^2*f (tr3 base)*hu
  · rw [piece3_at _ 2 (by decide) rfl,piece_at,tr3,p.pe]
    change _ = _ * (p.x^2 * p.ev T.V)
    rw [p.ve]
    apply p.ha.mul_right_cancel
    linear_combination p.x*p.k^3*f (tr3 base)*he - p.x^2*f (tr3 base)*hu

end Params
end Seven

end
end MST87
