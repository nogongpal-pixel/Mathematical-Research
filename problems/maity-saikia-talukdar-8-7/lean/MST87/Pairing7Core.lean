import MST87.Pairing
import MST87.Pick

namespace MST87
noncomputable section
open PowerSeries Finset
open scoped Classical

namespace Pairing7

lemma p_iff (d n : ℕ) :
    (∃ m : ℕ, n = d + 8*d*(m*(m+1)/2)) ↔
    (∃ x : ℤ, 0 < x ∧ x%2=1 ∧ d*x^2=(n:ℤ)) := by
  have e (m : ℕ) : (↑(d+8*d*(m*(m+1)/2)):ℤ) = d*(2*(m:ℤ)+1)^2 := by
    rw [show 8*d*(m*(m+1)/2)=4*d*(2*(m*(m+1)/2)) by ring,
      Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one m)]
    push_cast
    ring
  constructor
  · rintro ⟨m,rfl⟩
    exact ⟨2*m+1,by omega,by omega,(e m).symm⟩
  · rintro ⟨x,h,hx,he⟩
    refine ⟨x.toNat/2, Int.ofNat_inj.mp ?_⟩
    rw [e,show 2*(↑(x.toNat/2):ℤ)+1=x by omega, he]

lemma p_coeff (d n : ℕ) (_hd : 0 < d) :
    coeff n (X^d * psi (8*d)) =
      if ∃ x : ℤ, 0 < x ∧ x%2=1 ∧ d*x^2=(n:ℤ) then 1 else 0 := by
  rw [coeff_X_pow_mul', psi, coeff_mk, ← p_iff]
  by_cases h : d ≤ n
  · rw [if_pos h]
    exact if_congr (exists_congr fun m => by omega) rfl rfl
  · rw [if_neg h,if_neg (by rintro ⟨m,hm⟩;omega)]

lemma split_e (d : ℕ) (hd : 0 < d) :
    X^d * AA (24*d) = X^d * psi (8*d) - (X^(9*d) * psi (8*(9*d))) := by
  have h := congrArg (stretch (8*d) (by omega)) psi_cubic
  simp only [map_add,map_mul,stretch_X,stretch_psi _ _ 1 (by decide),
    stretch_psi _ _ 9 (by decide),stretch_AA (8*d) 3 (by omega) (by decide),
    Nat.mul_one, show 8*d*3=24*d by omega,show 8*d*9=8*(9*d) by omega] at h
  rw [h,mul_add,← mul_assoc,← pow_add,show d+8*d=9*d by omega,add_sub_cancel_right]

lemma unique_square {d : ℕ} (hd : 0 < d) (x y : ℤ) (hx : 0 < x) (hy : 0 < y)
    (h : (d:ℤ)*x^2=d*y^2) : x = y := by
  have hh := sq_eq_sq_iff_eq_or_eq_neg.mp ((mul_right_inj' (show (d:ℤ) ≠ 0 by omega)).mp h)
  omega

lemma e_coeff (d n : ℕ) (hd : 0 < d) :
    coeff n (X^d * AA (24*d)) =
      if ∃ x : ℤ, 0 < x ∧ x%2=1 ∧ x%3≠0 ∧ d*x^2=(n:ℤ) then 1 else 0 := by
  rw [split_e d hd,map_sub,p_coeff d n hd,p_coeff (9*d) n (by omega)]
  have e : (∃ x : ℤ, 0 < x ∧ x%2=1 ∧ ↑(9*d : ℕ)*x^2=(n:ℤ)) ↔
      ∃ x : ℤ, 0 < x ∧ x%2=1 ∧ x%3=0 ∧ d*x^2=(n:ℤ) := by
    constructor
    · rintro ⟨x,hx,ho,he⟩
      exact ⟨3*x,by omega,by omega,by omega,by rw [← he];push_cast;ring⟩
    · rintro ⟨x,hx,ho,h3,he⟩
      refine ⟨x/3,by omega,by omega,?_⟩
      rw [← he, Nat.cast_mul, Nat.cast_ofNat,show 9*(d:ℤ)*(x/3)^2=d*(3*(x/3))^2 by ring,
        show 3*(x/3)=x by omega]
  rw [if_congr e rfl rfl]
  split_ifs <;> norm_num
  all_goals rename_i h h₀ h₁
  · obtain ⟨x,hx,_,hz,h2⟩ := h₀
    obtain ⟨y,hy,_,hn,h3⟩ := h₁
    exact hn ((unique_square hd x y hx hy (h2.trans h3.symm)) ▸ hz)
  · obtain ⟨x,hx,ho,h2⟩ := h
    by_cases hz : x%3=0
    · exact h₀ ⟨x,hx,ho,hz,h2⟩
    · exact h₁ ⟨x,hx,ho,hz,h2⟩
  all_goals first
    | exact h (h₀.elim fun x hx => ⟨x,hx.1,hx.2.1,hx.2.2.2⟩)
    | exact h (h₁.elim fun x hx => ⟨x,hx.1,hx.2.1,hx.2.2.2⟩)

open Lattice

def r1 (x : ℤ) : Prop := 0 < x ∧ x%2=1 ∧ x%3≠0
def r2 (x : ℤ) : Prop := 0 < x ∧ x%2=1
def oneIf (P : ℤ → Prop) (x : ℤ) : ℤ := if P x then 1 else 0

lemma cfaux {d n : ℕ} (hd : 0 < d) (P : ℤ → Prop) (hp : ∀ x, P x → 0 < x)
    (k : ℕ) (hle : k ≤ n) :
    (if ∃ x : ℤ, P x ∧ (d:ℤ)*x^2=(k:ℤ) then (1:ℤ) else 0) =
      ∑ x ∈ I n, if k = Lattice.A d x then oneIf P x else 0 := by
  rw [← sum_filter]
  split_ifs with h
  · obtain ⟨x,hx,hk⟩ := h
    have h0 := hp _ hx
    rw [fix_A hd hle x (Int.ofNat_inj.mp ((intA d x).trans hk)),sum_pair (by omega)]
    simp [oneIf,hx,show ¬P (-x) from fun g => (by have := hp _ g;omega)]
  · refine (sum_eq_zero fun x hx => ?_).symm
    have hn : ¬P x := fun t => h ⟨x,t,by rw [← intA,← (mem_filter.mp hx).2]⟩
    simp [oneIf,hn]

def form (d : ℕ) (x y : ℤ) := (d:ℤ)*(x^2+6*y^2)
def box (n : ℕ) := I n ×ˢ I n
def reps (d n : ℕ) := (box n).filter fun p =>
  form d p.1 p.2 = n ∧ r1 p.1 ∧ r2 p.2

lemma form_iff (d n : ℕ) (x y : ℤ) :
    form d x y = n ↔ Lattice.A d x + Lattice.A (6*d) y = n := by
  rw [← Int.ofNat_inj (m:=Lattice.A d x + Lattice.A (6*d) y), Nat.cast_add,intA,intA, Nat.cast_mul,Nat.cast_ofNat]
  unfold form
  ring_nf

lemma e_series {d n : ℕ} (hd : 0 < d) (k : ℕ) (hle : k ≤ n) :
    coeff k (X^d * AA (24*d)) =
      ∑ x ∈ I n, if k = Lattice.A d x then oneIf r1 x else 0 := by
  rw [e_coeff d k hd,← cfaux hd r1 (fun _ h => h.1) k hle]
  simp only [r1,and_assoc]

lemma p_series {d n : ℕ} (hd : 0 < d) (k : ℕ) (hle : k ≤ n) :
    coeff k (X^d * psi (8*d)) =
      ∑ x ∈ I n, if k = Lattice.A d x then oneIf r2 x else 0 := by
  rw [p_coeff d k hd,← cfaux hd r2 (fun _ h => h.1) k hle]
  simp only [r2,and_assoc]

def gen (d : ℕ) : PS := (X^d * AA (24*d)) * (X^(6*d) * psi (8*(6*d)))

lemma card (d n : ℕ) (hd : 0 < d) : coeff n (gen d) = (#(reps d n) : ℤ) := by
  rw [gen, convolution (Lattice.A d) (Lattice.A (6*d)) (oneIf r1) (oneIf r2)
    (e_series hd) (p_series (by omega)),show (#(reps d n):ℤ) = ∑ _ ∈ reps d n, (1:ℤ) by simp,
    reps,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  simp only [form_iff,oneIf]
  split_ifs <;> norm_num <;> tauto

lemma box_of {d n : ℕ} (hd : 0<d) (p : ℤ × ℤ) (h : form d p.1 p.2 = n) :
    p ∈ box n := by
  have e := (form_iff d n _ _).mp h
  exact mem_product.mpr ⟨bounded hd _ (.inl (by omega)),
    bounded (show 0<6*d by omega) _ (.inl (by omega))⟩

lemma mem_reps {d n : ℕ} (hd : 0<d) (p : ℤ × ℤ) :
    p ∈ reps d n ↔ form d p.1 p.2 = n ∧ r1 p.1 ∧ r2 p.2 :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨box_of hd p h.1,h⟩⟩

def P (n : ℕ) := (reps 2 n).filter fun p => (p.1-p.2)%7=0
def M (n : ℕ) := (reps 2 n).filter fun p => (p.1+p.2)%7=0

lemma congr7 {n : ℕ} (hn : 7 ∣ n) (x y : ℤ) (h : form 2 x y = n) :
    (x-y)%7=0 ∨ (x+y)%7=0 := by
  have he : (7:ℤ) ∣ 2*(x-y)*(x+y) := by
    obtain ⟨k,hk⟩ := hn
    refine ⟨k-2*y^2,?_⟩
    unfold form at h
    rw [hk] at h
    push_cast at h
    linear_combination h
  rw [Int.dvd_iff_emod_eq_zero, Int.mul_emod] at he
  have hh : (2*(x-y))%7=0 ∨ (2*(x-y))%7=1 ∨ (2*(x-y))%7=2 ∨ (2*(x-y))%7=3 ∨
      (2*(x-y))%7=4 ∨ (2*(x-y))%7=5 ∨ (2*(x-y))%7=6 := by omega
  rcases hh with e|e|e|e|e|e|e <;> rw [e] at he <;> omega

lemma union_PM {n : ℕ} (hn : 7 ∣ n) : P n ∪ M n = reps 2 n := by
  ext p
  simp only [P,M,mem_union,mem_filter]
  constructor
  · rintro (h|h) <;> exact h.1
  · intro h
    exact (congr7 hn _ _ ((mem_reps (by decide) p).mp h).1).imp (fun e => ⟨h,e⟩) (fun e => ⟨h,e⟩)

lemma mem_inter_PM {n : ℕ} (p : ℤ × ℤ) : p ∈ P n ∩ M n ↔
    form 2 p.1 p.2 = n ∧ r1 p.1 ∧ r2 p.2 ∧ p.1%7=0 ∧ p.2%7=0 := by
  simp only [P,M,mem_inter,mem_filter,mem_reps (show (0:ℕ)<2 by decide),r1,r2]
  omega

def up (p : ℤ × ℤ) := (7*p.1,7*p.2)
def down (p : ℤ × ℤ) := (p.1/7,p.2/7)
lemma down_up {n : ℕ} (p : ℤ × ℤ) (hp : p ∈ P n ∩ M n) : up (down p)=p := by
  have e := (mem_inter_PM p).mp hp
  simp only [up,down,Prod.ext_iff]
  omega

lemma up_mem (n : ℕ) (p : ℤ × ℤ) : up p ∈ P n ∩ M n ↔ p ∈ reps 98 n := by
  simp only [mem_inter_PM, mem_reps (show (0:ℕ)<98 by decide),up,r1,r2]
  rw [show form 2 (7*p.1) (7*p.2) = form 98 p.1 p.2 by unfold form;push_cast;ring]
  omega

lemma card_PM {n : ℕ} (hn : 7 ∣ n) :
    #(P n) + #(M n) = #(reps 2 n) + #(reps 98 n) := by
  have e : #(reps 98 n) = #(P n ∩ M n) := by
    refine card_nbij' up down (fun p hp => (up_mem n p).mpr hp) ?_
      (fun p _ => by simp [up,down]) (fun p hp => down_up p hp)
    exact fun p hp => (up_mem n _).mp (by rw [down_up p hp];exact hp)
  rw [← card_union_add_card_inter, union_PM hn, e]

end Pairing7

end
end MST87
