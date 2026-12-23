import MST87.Pairing7Core

/-!
For 7 ∣ n, the pairs of positive odd integers x,y occurring in the coefficient
of degree n of gen 2 satisfy x≡±y modulo 7. The two signs count the pairs
divisible by 7 twice. Passing to signed pairs with x≡y, a change of variables
x=h−6j, y=h+j gives 2(x²+6y²)=14(h²+6j²). Negation pairs all nonzero j.
-/
namespace MST87
noncomputable section
open PowerSeries Finset
open scoped Classical

namespace Pairing7
open Lattice

def S (n : ℕ) := (box n).filter fun p => form 2 p.1 p.2 = n ∧
  p.1%2=1 ∧ p.1%3≠0 ∧ p.2%2=1 ∧ (p.1-p.2)%7=0
def R (n : ℕ) := (box n).filter fun p => form 14 p.1 p.2 = n ∧
  p.1%2=1 ∧ p.1%3≠0 ∧ p.2%2=0
lemma memS {n : ℕ} (p : ℤ × ℤ) : p ∈ S n ↔ form 2 p.1 p.2 = n ∧
    p.1%2=1 ∧ p.1%3≠0 ∧ p.2%2=1 ∧ (p.1-p.2)%7=0 :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨box_of (by decide) p h.1,h⟩⟩
lemma memR {n : ℕ} (p : ℤ × ℤ) : p ∈ R n ↔ form 14 p.1 p.2 = n ∧
    p.1%2=1 ∧ p.1%3≠0 ∧ p.2%2=0 :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨box_of (by decide) p h.1,h⟩⟩

def rot (p : ℤ × ℤ) := (p.1-6*p.2,p.1+p.2)
def inv (p : ℤ × ℤ) := ((p.1+6*p.2)/7,(p.2-p.1)/7)
lemma rot_iff (n : ℕ) (p : ℤ × ℤ) : rot p ∈ S n ↔ p ∈ R n := by
  rw [memS, memR]
  simp only [rot]
  rw [show form 2 (p.1-6*p.2) (p.1+p.2) = form 14 p.1 p.2 by unfold form;push_cast;ring]
  omega

lemma rot_inv {n : ℕ} (p : ℤ × ℤ) (h : p ∈ S n) : rot (inv p) = p := by
  have e := (memS p).mp h
  simp only [rot, inv, Prod.ext_iff]
  omega

lemma card_RS (n : ℕ) : #(R n) = #(S n) := by
  refine card_nbij' rot inv (fun p hp => (rot_iff n p).mpr hp) ?_
    (fun p _ => by simp only [inv,rot,Prod.ext_iff];omega) (fun p hp => rot_inv p hp)
  exact fun p hp => (rot_iff n _).mp (by rw [rot_inv p hp];exact hp)

def pos (p : ℤ × ℤ) := 0 < p.1
def swap (p : ℤ × ℤ) := (-p.1,-p.2)

lemma half (s : Finset (ℤ × ℤ)) (hm : ∀ p ∈ s, swap p ∈ s) (ho : ∀ p ∈ s, p.1%2=1) :
    #s = 2 * #(s.filter pos) := by
  have e : #(s.filter pos) = #(s.filter fun p => ¬pos p) := by
    refine card_nbij' swap swap ?_ ?_ (fun p _ => by simp [swap]) (fun p _ => by simp [swap])
    · intro p hp
      obtain ⟨h,hp⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hm p h,by simp only [pos,swap] at *;omega⟩
    · intro p hp
      obtain ⟨h,hp⟩ := mem_filter.mp hp
      have o := ho p h
      exact mem_filter.mpr ⟨hm p h,by simp only [pos,swap] at *;omega⟩
  rw [← filter_card_add_filter_neg_card_eq_card (s:=s) pos, ← e, two_mul]

lemma halves (n : ℕ) : #((R n).filter pos) = #((S n).filter pos) := by
  have hs : #(S n) = 2 * #((S n).filter pos) := by
    refine half _ ?_ (fun p h => ((memS p).mp h).2.1)
    intro p hp
    rw [memS] at hp ⊢
    simp only [swap,form,neg_sq] at *
    omega
  have hr : #(R n) = 2 * #((R n).filter pos) := by
    refine half _ ?_ (fun p h => ((memR p).mp h).2.1)
    intro p hp
    rw [memR] at hp ⊢
    simp only [swap,form,neg_sq] at *
    omega
  have h := card_RS n
  omega

def flip (p : ℤ × ℤ) := (p.1,-p.2)
def sndpos (p : ℤ × ℤ) := 0 < p.2
lemma split_S (n : ℕ) : #((S n).filter pos) = #(P n) + #(M n) := by
  have e1 : ((S n).filter pos).filter sndpos = P n := by
    ext p
    simp only [P,mem_filter,memS,mem_reps (show (0:ℕ)<2 by decide),r1,r2,sndpos,pos]
    tauto
  have ef (p : ℤ × ℤ) :
      flip p ∈ ((S n).filter pos).filter (fun p => ¬sndpos p) ↔ p ∈ M n := by
    simp only [M,mem_filter,memS,mem_reps (show (0:ℕ)<2 by decide),r1,r2,sndpos,pos,
      flip,form,neg_sq, sub_neg_eq_add]
    omega
  have e2 : #(M n) = #(((S n).filter pos).filter fun p => ¬sndpos p) :=
    card_nbij' flip flip (fun p hp => (ef p).mpr hp)
      (fun p hp => (ef _).mp (by rw [show flip (flip p)=p by simp [flip]];exact hp))
      (fun p _ => by simp [flip]) (fun p _ => by simp [flip])
  rw [← filter_card_add_filter_neg_card_eq_card (s:=(S n).filter pos) sndpos, e1, ←e2]

def axis (n : ℕ) := ((R n).filter pos).filter fun p => p.2=0
lemma split_R (n : ℕ) : #((R n).filter pos) =
    #(axis n) + 2 * #(((R n).filter pos).filter sndpos) := by
  let s := (R n).filter pos
  have e1 : (s.filter (fun p => ¬p.2=0)).filter sndpos = s.filter sndpos := by
    ext p
    simp only [mem_filter,sndpos]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,ne_of_gt h.2⟩,h.2⟩⟩
  have ef (p : ℤ × ℤ) : flip p ∈ (s.filter (fun p => ¬p.2=0)).filter
      (fun p => ¬sndpos p) ↔ p ∈ s.filter sndpos := by
    simp only [s,mem_filter,memR,sndpos,pos,flip,form,neg_sq]
    omega
  have e2 : #(s.filter sndpos) =
      #((s.filter (fun p => ¬p.2=0)).filter fun p => ¬sndpos p) :=
    card_nbij' flip flip (fun p hp => (ef p).mpr hp)
      (fun p hp => (ef _).mp (by rw [show flip (flip p)=p by simp [flip]];exact hp))
      (fun p _ => by simp [flip]) (fun p _ => by simp [flip])
  rw [← filter_card_add_filter_neg_card_eq_card (s:=s) fun p => p.2=0,
    ← filter_card_add_filter_neg_card_eq_card (s:=s.filter (fun p => ¬p.2=0)) sndpos,e1,←e2,two_mul]
  rfl

lemma mem_axis {n : ℕ} (p : ℤ × ℤ) :
    p ∈ axis n ↔ r1 p.1 ∧ (14:ℤ)*p.1^2 = n ∧ p.2=0 := by
  simp only [axis,mem_filter,memR,pos,form,r1]
  by_cases h : p.2=0
  · simp [h]
    tauto
  · simp [h]

lemma axis_coeff (n : ℕ) : (#(axis n):ℤ) = coeff n (X^14*AA 336) := by
  rw [show (336:ℕ)=24*14 by decide, e_coeff _ _ (by decide)]
  split_ifs with h
  · obtain ⟨x,hx,ho,ht,he⟩ := h
    have eq : axis n = {(x,0)} := by
      ext p
      rw [mem_axis,mem_singleton]
      constructor
      · rintro ⟨hp,he',e⟩
        exact Prod.ext (unique_square (d:=14) (by decide) p.1 x hp.1 hx
          (he'.trans he.symm)) e
      · rintro rfl
        exact ⟨⟨hx,ho,ht⟩,he,rfl⟩
    simp [eq]
  · have eq : axis n = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
      obtain ⟨⟨hx,ho,ht⟩,he,_⟩ := (mem_axis p).mp hp
      exact h ⟨p.1,hx,ho,ht,he⟩
    simp [eq]

lemma pi_coeff (n : ℕ) (f : PS) :
    coeff n (stretch 7 (by decide) (pick 7 0 f)) = if 7 ∣ n then coeff n f else 0 := by
  rw [coeff_stretch,coeff_pick,add_zero]
  split_ifs with h
  · rw [Nat.mul_div_cancel' h]
  · rfl

lemma coeff_aux (n : ℕ) : (2:ℤ) ∣
    coeff n (stretch 7 (by decide) (pick 7 0 (gen 2)) - (gen 98 + X^14*AA 336)) := by
  rw [map_sub,map_add,pi_coeff,card 2 n (by decide),card 98 n (by decide),← axis_coeff]
  by_cases h : 7 ∣ n
  · rw [if_pos h]
    have e := card_PM h
    have hs := split_S n
    have hr := split_R n
    have hh := halves n
    omega
  · have e : reps 98 n = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
      have he := ((mem_reps (by decide) p).mp hp).1
      unfold form at he
      push_cast at he
      omega
    have t : axis n = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
      have he := ((mem_axis p).mp hp).2.1
      omega
    simp [e,t,h]

lemma divis (g : PS) (h : ∀ n, (2:ℤ) ∣ coeff n g) : (2:PS) ∣ g := by
  refine ⟨mk fun n => coeff n g / 2,?_⟩
  ext n
  rw [show (2:PS) = PowerSeries.C (2:ℤ) by simp, coeff_C_mul,coeff_mk]
  exact (Int.mul_ediv_cancel' (h n)).symm

lemma aa_mod (d : ℕ) (hd : 0 < d) : (2:PS) ∣ AA d - F d := by
  obtain ⟨x,hx⟩ := Pairing.a2
  have h := congrArg (stretch d hd) hx
  simp only [map_sub,map_mul,map_ofNat,stretch_AA d 1 hd (by decide), stretch_F d hd 1 (by decide),
    Nat.mul_one] at h
  exact ⟨_, h⟩

lemma g_aux (d : ℕ) (hd : 0 < d) :
    (2:PS) ∣ F d^14 - AA (2*d) * psi (2*(2*d)) := by
  have h : (2:PS) ∣ F d^2-AA (2*d) := by
    obtain ⟨x,hx⟩ := Pairing.f2 d hd
    obtain ⟨y,hy⟩ := aa_mod (2*d) (by omega)
    exact ⟨x-y,by linear_combination hx-hy⟩
  have h4 : (2:PS) ∣ F d^4-F (2*(2*d)) := by
    have s := (Pairing.f2 d hd).trans (sub_dvd_pow_sub_pow _ _ 2)
    rw [show F d^4-F (2*(2*d)) = ((F d^2)^2-F (2*d)^2) + (F (2*d)^2-F (2*(2*d))) by ring]
    exact dvd_add s (Pairing.f2 _ (by omega))
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := h4.trans (sub_dvd_pow_sub_pow _ _ 3)
  obtain ⟨c,hc⟩ := Pairing.psi2 (2*(2*d)) (by omega)
  exact ⟨a*(F d^4)^3+AA (2*d)*(b-c),by
    linear_combination (F d^4)^3 * ha + AA (2*d)*(hb-hc)⟩

lemma g_mod (d : ℕ) (hd : 0 < d) : (2:PS) ∣
    (X^d * F (24*d))^14 - gen (2*d) := by
  have h := g_aux (24*d) (by omega)
  rw [gen,mul_pow,← pow_mul, mul_mul_mul_comm (X^(2*d):PS), ← pow_add,
    show 2*d+6*(2*d) = d*14 by omega,← mul_sub,show 24*(2*d)=2*(24*d) by omega,
    show 8*(6*(2*d))=2*(2*(24*d)) by omega]
  exact dvd_mul_of_dvd_right h _

lemma e_mod : (2:PS) ∣ (X^7 * F 168)^2 - X^14 * AA 336 := by
  obtain ⟨x,hx⟩ := Pairing.f2 168 (by decide)
  obtain ⟨y,hy⟩ := aa_mod 336 (by decide)
  rw [show (2:ℕ)*168=336 by decide] at hx
  exact ⟨X^14*(x-y),by linear_combination X^14*(hx-hy)⟩

lemma proj_mod : (2:PS) ∣ stretch 7 (by decide) (pick 7 0 ((X*F 24)^14)) -
    stretch 7 (by decide) (pick 7 0 (gen 2)) := by
  have a : (2:PS) ∣ (X*F 24)^14 - gen 2 := by simpa using g_mod 1 (by decide)
  obtain ⟨x,hx⟩ := a
  rw [← map_sub,←pick_sub,hx,show pick 7 0 (2*x)=2*pick 7 0 x from pick_const_mul 7 0 x 2,
    map_mul,map_ofNat]
  exact dvd_mul_right _ _

end Pairing7

theorem pairing7 :
    (2:PS) ∣ stretch 7 (by decide) (pick 7 0 ((X*F 24)^14)) -
      ((X^49 * F 1176)^14 + (X^7 * F 168)^2) := by
  obtain ⟨a,ha⟩ := Pairing7.proj_mod
  obtain ⟨b,hb⟩ := Pairing7.divis _ Pairing7.coeff_aux
  have g : (2:PS) ∣ (X^49 * F 1176)^14 - Pairing7.gen 98 := Pairing7.g_mod 49 (by decide)
  obtain ⟨c,hc⟩ := g
  obtain ⟨d,hd⟩ := Pairing7.e_mod
  exact ⟨a+b-c-d,by linear_combination ha + hb - hc - hd⟩
end
end MST87
