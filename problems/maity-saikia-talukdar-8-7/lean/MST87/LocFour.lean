import MST87.Series
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Localization.Defs
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Ideal.Quotient.Basic

namespace MST87.Seven
open PowerSeries
noncomputable section

namespace Loc
def mod2 : PS →+* PowerSeries (ZMod 2) := PowerSeries.map (Int.castRingHom (ZMod 2))
def i4 : Ideal PS := Ideal.span {(4:PS)}
abbrev R := PS ⧸ i4
def q : PS →+* R := Ideal.Quotient.mk _

lemma q_zero (a : PS) : q a = 0 ↔ (4:PS) ∣ a := by
  rw [q,Ideal.Quotient.eq_zero_iff_mem,i4,Ideal.mem_span_singleton]

lemma two_cf {a : PS} (h : (2:PS) ∣ a) (n : ℕ) : (2:ℤ) ∣ coeff n a := by
  obtain ⟨y,rfl⟩ := h
  rw [show (2:PS) = PowerSeries.C (2:ℤ) by simp,coeff_C_mul]
  exact dvd_mul_right _ _

lemma mod_zero (a : PS) : mod2 a = 0 ↔ (2:PS) ∣ a := by
  have c (n : ℕ) : coeff n (mod2 a) = 0 ↔ (2:ℤ) ∣ coeff n a := by
    rw [mod2, coeff_map]
    exact ZMod.intCast_zmod_eq_zero_iff_dvd (coeff n a) 2
  constructor
  · intro h
    refine ⟨mk fun n => coeff n a / 2,?_⟩
    ext n
    rw [show (2:PS) = PowerSeries.C (2:ℤ) by simp,coeff_C_mul,coeff_mk]
    exact (Int.mul_ediv_cancel' ((c n).mp (by rw [h,map_zero]))).symm
  · intro h
    ext n
    rw [map_zero]
    exact (c n).mpr (two_cf h n)

def denom : Submonoid PS where
  carrier := {a | mod2 a ≠ 0}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change mod2 (a*b) ≠ 0
    rw [map_mul]
    exact mul_ne_zero ha hb

def S : Submonoid R := denom.map q

lemma mem (a : PS) : a ∈ denom ↔ ¬(2:PS) ∣ a := not_congr (mod_zero a)

lemma cancel2 {a b : PS} (ha : a ∈ denom) (h : (2:PS) ∣ a*b) : (2:PS) ∣ b := by
  have e := (mod_zero _).mpr h
  rw [map_mul] at e
  exact (mod_zero _).mp ((mul_eq_zero.mp e).resolve_left ha)

lemma two_ne : (2:PS) ≠ 0 := by
  intro h
  have e := congrArg constantCoeff h
  rw [map_ofNat,map_zero] at e
  omega

lemma cancel4 {a b : PS} (ha : a ∈ denom) (h : (4:PS) ∣ a*b) : (4:PS) ∣ b := by
  have e := cancel2 ha ((show (2:PS) ∣ 4 from ⟨2,by norm_num⟩).trans h)
  obtain ⟨y,rfl⟩ := e
  obtain ⟨z,hz⟩ := h
  have ey : (2:PS) ∣ a*y := by
    refine ⟨z,mul_left_cancel₀ two_ne ?_⟩
    rw [mul_left_comm (2:PS) a,hz,← mul_assoc,show (2:PS)*2=4 by norm_num]
  obtain ⟨w,hw⟩ := cancel2 ha ey
  exact ⟨w,by rw [hw,← mul_assoc,show (2:PS)*2=4 by norm_num]⟩

end Loc

open Loc

abbrev L4 := Localization S

def red : PS →+* L4 := (algebraMap R L4).comp q

theorem red_zero (a : PS) : red a = 0 ↔ (4:PS) ∣ a := by
  change algebraMap R L4 (q a) = 0 ↔ _
  constructor
  · intro h
    obtain ⟨s,hs⟩ := (IsLocalization.map_eq_zero_iff S L4 (q a)).mp h
    obtain ⟨b,hb,he⟩ := Submonoid.mem_map.mp s.property
    rw [← he,←map_mul] at hs
    exact cancel4 hb ((q_zero _).mp hs)
  · intro h
    rw [(q_zero a).mpr h,map_zero]

theorem red_unit (a : PS) (h : ¬(2:PS) ∣ a) : IsUnit (red a) :=
  IsLocalization.map_units L4 (⟨q a, Submonoid.mem_map.mpr ⟨a,(mem _).mpr h,rfl⟩⟩ : S)

theorem red_four : (4:L4) = 0 := by
  rw [←map_ofNat red,red_zero]

theorem two_dvd (a : PS) (h : (2:PS) ∣ a) : 2 * red a = 0 := by
  obtain ⟨x,rfl⟩ := h
  rw [map_mul,map_ofNat,←mul_assoc,show (2:L4)*2=4 by norm_num,red_four,zero_mul]

theorem nonunit_two (x : L4) (h : ¬IsUnit x) : 2*x = 0 := by
  obtain ⟨⟨t,m⟩,e⟩ := IsLocalization.surj S x
  obtain ⟨a,ha⟩ : ∃ a, q a = t := Ideal.Quotient.mk_surjective t
  change x * algebraMap R L4 m = algebraMap R L4 t at e
  rw [←ha] at e
  change x * algebraMap R L4 m = red a at e
  have hd : (2:PS) ∣ a := by
    by_contra hs
    have u : IsUnit (x * algebraMap R L4 m) := by rw [e]; exact red_unit a hs
    exact h (isUnit_of_mul_isUnit_left u)
  apply (IsLocalization.map_units L4 m).mul_left_eq_zero.mp
  rw [mul_assoc,e,two_dvd a hd]

theorem two_square (x : L4) (h : 2*x^2 = 0) : 2*x = 0 := by
  by_cases hu : IsUnit x
  · apply hu.mul_left_eq_zero.mp
    rw [mul_assoc,←pow_two,h]
  · exact nonunit_two x hu

theorem red_unit_coeff (a : PS) (n : ℕ) (h : ¬(2:ℤ) ∣ coeff n a) : IsUnit (red a) :=
  red_unit a fun hd => h (two_cf hd n)

theorem red_unit_const (a : PS) (h : ¬(2:ℤ) ∣ constantCoeff a) : IsUnit (red a) := by
  apply red_unit_coeff a 0
  rwa [coeff_zero_eq_constantCoeff]

theorem red_two_ne : (2:L4) ≠ 0 := by
  intro h
  rw [←map_ofNat red, red_zero] at h
  obtain ⟨w,hw⟩ := h
  have e := congrArg constantCoeff hw
  rw [map_mul,map_ofNat,map_ofNat] at e
  omega

instance : Nontrivial L4 := ⟨2,0,red_two_ne⟩

end
end MST87.Seven
