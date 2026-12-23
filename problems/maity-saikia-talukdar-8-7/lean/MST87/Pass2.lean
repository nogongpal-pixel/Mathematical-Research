import MST87.System
import MST87.SecondPoly
namespace MST87
noncomputable section
open PowerSeries
namespace Cubic

lemma get_dvd {m i : ℕ} {a b : PS} (e : (512:PS) ∣ a-b) :
    (512:PS) ∣ pick m i a - pick m i b := by
  obtain ⟨x,hx⟩ := e
  refine ⟨pick m i x, ?_⟩
  rw [← pick_sub,hx]
  exact pick_const_mul _ _ _ 512

lemma jj_projection : (512:PS) ∣ (Q:PS)*get2 JJ - (D:PS)*P z :=
  first_pick Q_z J_exact

def mixed : PS := (1-2*r) * homP (r-r^2-tr z) (tr L)

lemma DQ_step : (512:PS) ∣ tr (H*L^2)*get2 JJ - ee*mixed := by
  obtain ⟨a,ha⟩ := jj_projection
  refine ⟨(↑(Q⁻¹):PS)*tr (H*L^2)*a,?_⟩
  apply (Units.mul_right_inj Q).mp
  have hu : (Q:PS) * (↑(Q⁻¹):PS) = 1 := Q.val_inv
  have hm : mixed = (1-2*r) * (tr L^3 * P z) := by
    rw [mixed,← zeta_change,p_scale]
  rw [hm,map_mul,map_pow]
  linear_combination (tr H*tr L^2)*ha +
    (tr L^2 * P z)*DQ - (512*a*tr H*tr L^2)*hu

lemma proj_mix : get2 mixed = ↑(Cc^2) * b2 z := by
  have hr : r^3 = tr z * (1-2*tr z) := by rw [← cq3,zeta]
  have h : tr L = 1-4*tr z := by rw [L,map_sub,map_one,map_mul,map_ofNat]
  have t0 : b0 (tr z) = tr (b0 z) := by simp only [b0,map_add,map_sub,map_mul,map_ofNat,map_pow]
  have t1 : b1 (tr z) = tr (b1 z) := by simp only [b1,map_add,map_sub,map_mul,map_ofNat,map_pow]
  have t2 : b2 (tr z) = tr (b2 z) := by simp only [b2,map_add,map_sub,map_mul,map_ofNat,map_pow]
  rw [mixed,h,b_poly hr,t0,t1,t2,proj]

theorem two_picks : (512:PS) ∣ get2 (get2 JJ) - (E:PS)*G z := by
  have h : (512:PS) ∣ get2 (tr (H*L^2)*get2 JJ) - get2 (ee*mixed) := get_dvd DQ_step
  have he : ((E/Cc^2:U):PS) * ((↑(Cc^2):PS) * b2 z) = ↑E * b2 z := by
    rw [← mul_assoc,← Units.val_mul,div_mul_cancel]
  rw [trmul,ee,trmul,proj_mix,he] at h
  apply div_unit (a:=H*L^2) (by simp [H,L,cc_z])
  have hx : (512:PS) ∣ b2 z - H * L^2 * G z := b_cert z
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := hx
  exact ⟨a+(E:PS)*b,by linear_combination ha + (E:PS)*hb⟩

theorem two_cubics (n : ℕ) :
    t (36*n+33) ≡ coeff n ((E:PS)*G z) [ZMOD 512] := by
  obtain ⟨b,hb⟩ := two_picks
  have e : coeff n (get2 (get2 JJ)) = t (36*n+33) := by
    rw [get2, coeff_pick,coeff_pick, JJ,coeff_mk,← coeff_four]
    congr 1
    omega
  rw [← e,Int.modEq_iff_dvd,← map_sub,← neg_sub,hb,map_neg,
    ← map_ofNat (PowerSeries.C (R := ℤ)) 512,coeff_C_mul]
  exact dvd_neg.mpr (dvd_mul_right _ _)

end Cubic

end
end MST87
