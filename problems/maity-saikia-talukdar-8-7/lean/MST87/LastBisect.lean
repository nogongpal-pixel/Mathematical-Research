import MST87.Units
import MST87.Pick
import MST87.BisectionFull

/-!
At the last bisection the denominator (1−3v)^4(1+v)^6 can be replaced
by (1+v)^10 modulo 16. Multiplication by (1−v)^10 now leaves the even
denominator (1−v²)^10. The odd part of the numerator, modulo 16, is
4v(1−v²)^5. Coefficient selection is integral throughout.
-/

namespace MST87.Cubic
open PowerSeries
noncomputable section
namespace Last

def baseV := u 1^2 * u 6^4 / (u 2^4 * u 3^2)
def baseE := u 1^13 * u 6^7 / (u 2^19 * u 3^2)
def baseG := u 1 * u 3^5 / (u 2^5 * u 6)
def baseK := u 1^10 * u 2^2 * u 6^16 / u 3^29

def VH := u 3^3 * u 2^2 * u 12 / (u 1 * u 4^3 * u 6^2)
def VW := u 1^3 * u 12 / (u 3 * u 4^3)
def v : PS := X * dbl (baseV:PS)

def poly (t : PS) := -3+2*t-6*t^2+4*t^3-8*t^4
def num (t : PS) := -3-10*t-18*t^2-14*t^3-11*t^4

lemma dbV : dbU baseV = u 2^2 * u 12^4 / (u 4^4 * u 6^2) := by
  unfold dbU baseV
  rw [map_div,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,
    tu 2 1 (by decide) (by decide),tu 2 6 (by decide) (by decide),
    tu 2 2 (by decide) (by decide),tu 2 3 (by decide) (by decide)]

lemma dbG : dbU baseG = u 2 * u 6^5 / (u 4^5 * u 12) := by
  unfold dbU baseG
  rw [map_div,map_mul,map_mul,map_pow,map_pow,
    tu 2 1 (by decide) (by decide),tu 2 6 (by decide) (by decide),
    tu 2 2 (by decide) (by decide),tu 2 3 (by decide) (by decide)]

lemma unitE : E * (VW^4 * VH^2) = dbU baseE := by
  unfold E VW VH baseE dbU
  simp only [map_div,map_mul,map_pow,tu 2 1 (by decide) (by decide),
    tu 2 6 (by decide) (by decide), tu 2 2 (by decide) (by decide),tu 2 3 (by decide) (by decide)]
  norm_num
  unit_calc

lemma unitK : baseK * baseG^5 = baseE * baseV := by
  unfold baseK baseE baseG baseV
  unit_calc

lemma unitZ : Z * VH = dbU baseV := by
  rw [dbV]
  unfold Z VH
  unit_calc


def scale := u 4^4 * u 6^2
lemma uc : (scale:PS) = Bisection.u := by
  simp only [scale, Units.val_mul,Units.val_pow_eq_pow_val,val_u,Bisection.u]

lemma vc : v * (scale:PS) = Bisection.v := by
  rw [v, mul_assoc,val_db,dbV,← Units.val_mul,scale,div_mul_cancel]
  simp only [Units.val_mul,Units.val_pow_eq_pow_val,val_u,Bisection.v,mul_assoc]

lemma vh : (VH:PS) = 1 + v := by
  apply (Units.mul_left_inj (scale * u 1)).mp
  have h : VH * (scale * u 1) = u 3^3 * (u 2^2 * u 4 * u 12) := by
    unfold VH scale
    unit_calc
  rw [← Units.val_mul, h, Units.val_mul scale, ← mul_assoc (1 + v), add_mul, one_mul, vc,uc,
    ← Bisection.h_eq,val_u,Bisection.h]
  simp only [Units.val_mul,Units.val_pow_eq_pow_val,val_u,Bisection.r]

lemma vw : (VW:PS) = 1-3*v := by
  apply (Units.mul_left_inj (scale * u 3)).mp
  have h : VW * (scale * u 3) = u 1^3 * (u 4 * u 6^2 * u 12) := by
    unfold VW scale
    unit_calc
  rw [← Units.val_mul, h, Units.val_mul scale, ← mul_assoc (1 - 3*v), sub_mul, one_mul,
    mul_assoc 3 v, vc,uc,← Bisection.w_eq,val_u,Bisection.w]
  simp only [Units.val_mul,Units.val_pow_eq_pow_val,val_u,Bisection.s]

lemma vg : dbl (baseG:PS) = 1-v^2 := by
  apply (Units.mul_left_inj (scale^2 * u 12)).mp
  have h : dbU baseG * (scale^2 * u 12) = u 2 * u 4^3 * u 6^9 := by
    rw [dbG]
    unfold scale
    unit_calc
  rw [val_db, ← Units.val_mul, h, Units.val_mul (scale^2),
    ← mul_assoc (1-v^2), Units.val_pow_eq_pow_val, sub_mul,one_mul,← mul_pow v,vc,uc]
  rw [val_u, ← Bisection.prod4b, ← Bisection.prod4, Bisection.prod4a]
  simp only [Units.val_mul,Units.val_pow_eq_pow_val,val_u]

lemma ve : (E:PS) * ((1-3*v)^4 * (1+v)^2) = dbl (baseE:PS) := by
  rw [← vw,← vh,← Units.val_pow_eq_pow_val,← Units.val_pow_eq_pow_val,← Units.val_mul,
    ← Units.val_mul, unitE,val_db]

lemma vz : z*(1+v) = v := by rw [← vh,z,mul_assoc,← Units.val_mul,unitZ,v,val_db]

lemma poly_subst (a t : PS) (h : a*(1+t)=t) : poly a * (1+t)^4 = num t := by
  calc
    _ = -3*(1+t)^4 + 2*(a*(1+t))*(1+t)^3 - 6*(a*(1+t))^2*(1+t)^2 +
      4*(a*(1+t))^3*(1+t) - 8*(a*(1+t))^4 := by unfold poly; ring
    _ = _ := by rw [h,num];ring

lemma clear_den :
    ((E:PS) * poly z) * ((1-3*v)^4 * (1+v)^6) = dbl (baseE:PS) * num v := by
  rw [← ve, ← poly_subst z v vz]
  ring

def err (t : PS) := t+6*t^3+16*t^5+76*t^7+97*t^9+54*t^11+6*t^13

def evenP (t : PS) :=
  -3-53*t-111*t^2-705*t^3-1497*t^4-1343*t^5-373*t^6-11*t^7

lemma num_expand (t : PS) :
    num t * (1-t)^10 = evenP (t^2) + 4*t*(1-t^2)^5 + 16 * err t := by
  unfold num evenP err
  ring

lemma denom_mod (t : PS) : (16:PS) ∣ (1+t)^10-(1-3*t)^4*(1+t)^6 := by
  refine ⟨(1+t)^6*(t-3*t^2+7*t^3-5*t^4),?_⟩
  ring

lemma subst :
    (16:PS) ∣ ((E:PS) * poly z) * dbl ((baseG:PS)^10) -
      dbl (baseE:PS) * (evenP (v^2) + 4*v*(1-v^2)^5) := by
  obtain ⟨e,he⟩ := denom_mod v
  have de : (1-v^2)^10 = ((1-3*v)^4*(1+v)^6 + 16*e) * (1-v)^10 := by
    rw [← he, add_sub_cancel, ← mul_pow]
    ring
  refine ⟨(E:PS) * poly z * e * (1-v)^10 + dbl (baseE:PS) * err v,?_⟩
  rw [map_pow,vg,de,← mul_assoc,mul_add,clear_den,add_mul,mul_assoc (dbl (baseE:PS)),num_expand]
  ring

lemma even_r :
    evenP (v^2) = dbl (evenP (1-(baseG:PS))) := by
  have ev : v^2 = dbl (1-(baseG:PS)) := by rw [map_sub,map_one,vg,sub_sub_cancel]
  rw [ev]
  simp only [evenP,map_mul,map_pow,map_sub,map_neg,map_ofNat]

lemma odd_r :
    dbl (baseE:PS) * (4*v*(1-v^2)^5) = X * dbl (4 * (baseK:PS) * (baseG:PS)^10) := by
  have k : (baseK:PS) * (baseG:PS)^5 = (baseE:PS) * (baseV:PS) := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, unitK, Units.val_mul]
  rw [← vg,v,show 4 * (baseK:PS) * (baseG:PS)^10 =
    4 * ((baseK:PS) * (baseG:PS)^5) * (baseG:PS)^5 by ring, k]
  simp only [map_mul,map_pow,map_ofNat]
  ring

lemma projected :
    pick 2 1 (dbl (baseE:PS) * (evenP (v^2) + 4*v*(1-v^2)^5)) =
      4 * (baseK:PS) * (baseG:PS)^10 := by
  have e (x : PS) : pick 2 1 (dbl x) = 0 := by
    simpa using pick_only 2 1 0 (by decide) (by decide) (by decide) x
  have o (x : PS) : pick 2 1 (X*dbl x) = x := by
    simpa using pick_only 2 1 1 (by decide) (by decide) (by decide) x
  rw [mul_add,odd_r,even_r,← map_mul,pick_add,e,o,zero_add]

lemma pick_const (n : ℕ) (f : PS) : pick 2 1 ((n:PS)*f) = (n:PS)*pick 2 1 f :=
  pick_const_mul 2 1 f n

lemma odd_mod :
    (16:PS) ∣ pick 2 1 ((E:PS) * poly z) - 4*(baseK:PS) := by
  obtain ⟨x,hx⟩ := subst
  have h := congrArg (pick 2 1) hx
  rw [pick_sub,projected,mul_comm ((E:PS) * poly z),pick_mul 2 1 (by decide) (by decide),
    show pick 2 1 (16*x) = 16 * pick 2 1 x from pick_const 16 x] at h
  apply ((baseG ^ 10).isUnit.dvd_mul_right).mp
  refine ⟨pick 2 1 x,?_⟩
  rw [Units.val_pow_eq_pow_val,sub_mul,mul_comm (pick 2 1 _)]
  exact h

lemma four (d : ℕ) (hd : 0 < d) : (4:PS) ∣ F d ^ 4 - F (2*d)^2 := by
  have h := gauss d hd
  rw [show F d ^ 4 = (F d ^ 2)^2 by ring,← h,theta]
  generalize PowerSeries.mk _ = g
  refine ⟨(g+g^2)*F (2*d)^2,?_⟩
  ring

lemma k_mod : (4:PS) ∣ (baseK:PS)-smallForm := by
  have hc : (baseK:PS) * ↑(u 3^29) = F 1^10 * F 2^2 * F 6^16 := by
    rw [← Units.val_mul,baseK,div_mul_cancel]
    simp only [Units.val_mul,Units.val_pow_eq_pow_val,val_u]
  apply ((u 3^29).isUnit.dvd_mul_right).mp
  rw [sub_mul,hc,Units.val_pow_eq_pow_val,val_u,smallForm]
  have a : (4:PS) ∣ F 1^4 - F 2^2 := four 1 (by decide)
  have b : (4:PS) ∣ F 3^4 - F 6^2 := four 3 (by decide)
  have c := b.trans (sub_dvd_pow_sub_pow (F 3^4) (F 6^2) 8)
  rw [show F 1^10 * F 2^2 * F 6^16 - F 1^14 * F 3^3 * F 3^29 =
    -(F 1^10 * F 6^16 * (F 1^4-F 2^2)) -
      F 1^14 * ((F 3^4)^8-(F 6^2)^8) by ring]
  exact dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_right a _)) (dvd_mul_of_dvd_right c _)

end Last

open Last

theorem last_bisect :
    (512:PS) ∣ pick 2 1 ((E:PS) * (32 * (-3+2*z-6*z^2+4*z^3-8*z^4))) - 128 * smallForm := by
  change (512:PS) ∣ pick 2 1 ((E:PS) * (32 * poly z)) - 128 * smallForm
  rw [mul_left_comm (E:PS),show pick 2 1 (32*((E:PS) * poly z)) =
    32 * pick 2 1 ((E:PS) * poly z) from Last.pick_const 32 _]
  obtain ⟨a,ha⟩ := odd_mod
  obtain ⟨b,hb⟩ := k_mod
  exact ⟨a+b,by linear_combination 32*ha + 128*hb⟩

end
end MST87.Cubic
