import MST87.CubicProof
import MST87.ShortGlue
import Mathlib.Tactic.Abel

namespace MST87
open PowerSeries
noncomputable section
namespace Cubic
abbrev tr := stretch 3 (by decide)
abbrev U := PSˣ

def u (i : ℕ) : U := ⟨F i, invOfUnit (F i) 1,
    mul_invOfUnit _ _ (cc_F i), invOfUnit_mul _ _ (cc_F i)⟩
def turn (i : ℕ) (hi : 0 < i) : U →* U := Units.map (stretch i hi).toMonoidHom
abbrev trU := turn 3 (by decide)
abbrev dbU := turn 2 (by decide)
lemma tu (i d : ℕ) (hi : 0 < i) (hd : 0 < d) :
    turn i hi (u d) = u (i*d) := Units.ext (stretch_F i hi d hd)
lemma val_tr (x : U) : tr (x:PS) = ↑(trU x) := rfl
lemma val_db (x : U) : dbl (x:PS) = ↑(dbU x) := rfl
lemma val_u (i : ℕ) : (u i : PS) = F i := rfl

lemma val_frac (x y : U) {p : PS} (e : p * (y:PS) = (x:PS)) :
    p = ((x/y : U) : PS) :=
  (Units.mul_left_inj y).mp (by rw [e,← Units.val_mul,div_mul_cancel])

def th (i : ℕ) := u i^2 / u (2*i)
def ps (i : ℕ) := u (2*i)^2 / u i
def au (i : ℕ) := u (2*i)*u (3*i)^2 / (u i*u (6*i))
def bu (i : ℕ) := u i*u (6*i)^2 / (u (2*i)*u (3*i))

theorem theta_U (i : ℕ) (hi : 0 < i) : theta i = (th i : PS) :=
  val_frac (u i^2) (u (2*i)) (by rw [Units.val_pow_eq_pow_val]; exact gauss i hi)

theorem psi_U (i : ℕ) (hi : 0 < i) : psi i = (ps i : PS) :=
  val_frac (u (2*i)^2) (u i) (by rw [Units.val_pow_eq_pow_val]; exact psi_prod i hi)

theorem AA_U (i : ℕ) : AA i = (au i : PS) :=
  val_frac _ _ (by simp only [Units.val_mul,Units.val_pow_eq_pow_val,val_u,AA_clear])

theorem BB_U (i : ℕ) : BB i = (bu i : PS) :=
  val_frac _ _ (by simp only [Units.val_mul,Units.val_pow_eq_pow_val,val_u,BB_clear])

def Cc := u 1*u 6^3/(u 2*u 3^3)
def Z := u 1*u 12^3/(u 3^3*u 4)
def Q := u 1^2*u 4*u 6^9/(u 2^3*u 3^6*u 12^3)
def D := u 1^4*u 4*u 6^11/(u 2^4*u 3^12*u 12)
def E := u 2^9*u 6^2*u 12/(u 1^10*u 3^2*u 4)
def z : PS := X * (Z:PS)
def r : PS := X * tr (Cc:PS)

macro "unit_calc" : tactic => `(tactic|
  (apply Additive.ofMul.injective
   simp only [ofMul_mul,ofMul_div,ofMul_pow,ofMul_inv,ofMul_one]
   abel))

lemma Cc_cube : Cc^3 = Z * Q := by
  unfold Cc Z Q
  unit_calc

lemma Cc_sq : Cc^2 = dbU Cc * Q := by
  unfold Cc Q dbU
  simp only [map_div,map_mul,map_pow,tu 2 1 (by decide) (by decide),
    tu 2 2 (by decide) (by decide),tu 2 3 (by decide) (by decide),tu 2 6 (by decide) (by decide)]
  norm_num
  unit_calc

lemma r_cube : r^3 = tr (z * (Q:PS)) := by
  rw [r,mul_pow, ← map_pow, ← Units.val_pow_eq_pow_val,Cc_cube,Units.val_mul,
    z,mul_assoc,map_mul tr X,show tr X = X^3 from stretch_X _ _]
end Cubic

end
end MST87
