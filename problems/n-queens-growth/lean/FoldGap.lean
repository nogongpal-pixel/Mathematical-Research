import RootPowers
import Tilt
import Shift
import GridPrice

/-! An exponentially amplified rational gap pays for the deleted boundary.
All parameters of the original grid are held fixed. -/
namespace QueensFold
open QueensGrowth QueensGrid
variable {k q H s l a b K F : Nat}

private theorem gap_two (ha : 0<a) (h : a<b) : 2*a^a ≤ b^a := by
  apply Nat.le_of_mul_le_mul_left _ ha
  calc
    _ = (a+a)*a^a := by rw [← Nat.two_mul]; ac_rfl
    _ ≤ a*(a+1)^a := QueensAzuma.power_lower a a
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

theorem boundary_gap (ha : 0<a) (h : a<b) (hq : 0<q) (hH : 0<H) (hF : 0<F) :
    Eventually fun k => ∀ s l K : Nat, k*k ≤ q*s → l ≤ H*k → K ≤ (F*k)^6 →
      a^s*K^l ≤ b^s := by
  let m := 6*(H*a)*q
  have hm : 0<m := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.mul_pos hH ha)) hq
  refine ⟨(10*F*m+4)*m,?_⟩
  intro k large s l K floor lost cap
  have small : (K^l)^a ≤ 2^s := by
    apply le_pow_cancel hq
    calc
      _ ≤ ((((F*k)^6)^l)^a)^q := by
        exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.pow_le_pow_left cap _) _) _
      _ ≤ ((((F*k)^6)^(H*k))^a)^q := by
        apply Nat.pow_le_pow_left
        apply Nat.pow_le_pow_left
        have hk := Nat.lt_of_lt_of_le (Nat.mul_pos (show 0<10*F*m+4 by omega) hm) large
        exact Nat.pow_le_pow_right (Nat.pow_pos (Nat.mul_pos hF hk)) lost
      _ = ((F*k)^m)^k := by simp only [← Nat.pow_mul,m]; congr 1; ac_rfl
      _ ≤ (2^k)^k := Nat.pow_le_pow_left (Root.poly_exp F hm (by omega) large) _
      _ ≤ (2^s)^q := by
        rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm s q]
        exact Nat.pow_le_pow_right (by decide) floor
  apply le_pow_cancel ha
  rw [Nat.mul_pow]
  calc
    _ ≤ (a^s)^a * 2^s := Nat.mul_le_mul_left _ small
    _ = (2*a^a)^s := by rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm s a,Nat.mul_comm]
    _ ≤ (b^a)^s := Nat.pow_le_pow_left (gap_two ha h) _
    _ = _ := by rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm a s]


private theorem cube_gap (ha : 0<a) (h : a<b) :
    ∃ p, 0<p ∧ a*(p+1)^3 < b*p^3 := by
  let p := 4*b+1
  have big : 3 ≤ p := by unfold p; omega
  have slack : a*(p+1) < b*(p+1-3) := by
    have t := Nat.mul_le_mul_right p h
    rw [Nat.succ_mul] at t
    rw [Nat.mul_succ a p,Nat.mul_sub,Nat.mul_succ b p,Nat.mul_comm b 3]
    unfold p at *
    omega
  refine ⟨p,by omega,?_⟩
  have f : a*(p+1)^3 * (p+1-3) < b*p^3 * (p+1-3) := by
    calc
      _ = a*((p+1)^3 * (p+1-3)) := Nat.mul_assoc _ _ _
      _ ≤ a*(p^3*(p+1)) := Nat.mul_le_mul_left a (QueensShift.bernoulli p 3)
      _ = (a*(p+1))*p^3 := by ac_rfl
      _ < (b*(p+1-3))*p^3 := Nat.mul_lt_mul_of_pos_right slack (Nat.pow_pos (by omega))
      _ = _ := by ac_rfl
  exact Nat.lt_of_mul_lt_mul_right f

theorem relative_gap (ha : 0<a) (h : a<b) (hq : 0<q) (hH : 0<H) (hF : 0<F) :
    Eventually fun k => ∀ s l K t r w : Nat, k*k ≤ q*s → l ≤ H*k → K ≤ (F*k)^6 →
      t ≤ s+l → r*b ≤ w*a → (r*t^3)^s*K^l ≤ (w*s^3)^s := by
  obtain ⟨p,hp,g⟩ := cube_gap ha h
  obtain ⟨M,hM⟩ := boundary_gap (Nat.mul_pos ha (Nat.pow_pos (by omega))) g hq hH hF
  refine ⟨M+q*(H*p)+1,?_⟩
  intro k large s l K t r w floor lost cap ts rw'
  have close : l*p ≤ s := by
    apply Nat.le_of_mul_le_mul_left _ hq
    calc
      _ ≤ q*(H*k*p) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ lost)
      _ = q*(H*p)*k := by ac_rfl
      _ ≤ k*k := Nat.mul_le_mul_right k (by omega)
      _ ≤ _ := floor
  have localGap : t*p ≤ s*(p+1) := by
    have e := Nat.mul_le_mul_right p ts
    rw [Nat.add_mul] at e
    rw [Nat.mul_succ]
    omega
  have ratio : r*t^3*(b*p^3) ≤ w*s^3*(a*(p+1)^3) := by
    calc
      _ = r*b*(t*p)^3 := by rw [Nat.mul_pow]; ac_rfl
      _ ≤ w*a*(s*(p+1))^3 := Nat.mul_le_mul rw' (Nat.pow_le_pow_left localGap _)
      _ = _ := by rw [Nat.mul_pow]; ac_rfl
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (Nat.mul_pos (show 0<b by omega) (Nat.pow_pos hp)) :
    0 < (b*p^3)^s)
  calc
    _ = (r*t^3*(b*p^3))^s*K^l := by rw [Nat.mul_pow (r*t^3)]; ac_rfl
    _ ≤ (w*s^3*(a*(p+1)^3))^s*K^l := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ratio _)
    _ = (w*s^3)^s*((a*(p+1)^3)^s*K^l) := by rw [Nat.mul_pow (w*s^3),Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ (hM k (by omega) s l K floor lost cap)

end QueensFold
