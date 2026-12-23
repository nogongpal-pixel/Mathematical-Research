import KS.Count
namespace KS
open Finset
noncomputable section
namespace Had
abbrev Q := ℤ × ℤ × ℤ × ℤ
def norm (x : Q) : ℤ := x.1^2+x.2.1^2+x.2.2.1^2+x.2.2.2^2
def sum (x : Q) : ℤ := x.1+x.2.1+x.2.2.1+x.2.2.2
def H (x : Q) : Q :=
  (sum x, 2*(x.1+x.2.1)-sum x, 2*(x.1+x.2.2.1)-sum x, 2*(x.1+x.2.2.2)-sum x)
def mul (m : ℤ) (x : Q) : Q := (m*x.1,m*x.2.1,m*x.2.2.1,m*x.2.2.2)
def div (m : ℤ) (x : Q) : Q := (x.1/m,x.2.1/m,x.2.2.1/m,x.2.2.2/m)
def flip (x : Q) : Q := (-x.1,x.2)
theorem hh (x : Q) : H (H x) = mul 4 x := by
  simp only [H,sum,mul,Prod.mk.injEq]
  exact ⟨by ring,by ring,by ring,by ring⟩
theorem nh (x : Q) : norm (H x) = 4 * norm x := by
  unfold norm H sum
  ring
theorem parity (x : ℤ) : x^2%4 = x%2 := by
  have t : x = 2*(x/2) + x%2 := by omega
  rcases (show x%2=0 ∨ x%2=1 by omega) with e|e
  · rw [e, show x=2*(x/2) by omega, mul_pow]
    omega
  · have h : x^2=4*((x/2)^2+x/2)+1 := by
      calc
        _ = (2*(x/2)+1)^2 := congrArg (·^2) (by omega)
        _ = _ := by ring
    omega

theorem parNorm (x : Q) :
    norm x % 4 = (x.1%2+x.2.1%2+x.2.2.1%2+x.2.2.2%2)%4 := by
  unfold norm
  have h1 := parity x.1
  have h2 := parity x.2.1
  have h3 := parity x.2.2.1
  have h4 := parity x.2.2.2
  omega

theorem points (n : ℕ) :
    ∃ s : Finset Q, (∀ x, x ∈ s ↔ norm x = (n:ℤ)) ∧ cf n (T^4) = s.card := by
  obtain ⟨s,hs,e⟩ := (countT.mul (countT.mul (countT.mul countT))) n
  refine ⟨s,fun x => ?_, by rw [show T^4 = T*(T*(T*T)) by ring]; exact e⟩
  simp only [hs, true_and]
  rw [← Nat.cast_inj (R:=ℤ)]
  simp only [norm,pow_two,Nat.cast_add,Int.natAbs_mul_self,add_assoc]

set_option maxHeartbeats 1400000 in
theorem four (n : ℕ) (hn : n%2=1) : cf (4*n) (T^4) = 3 * cf n (T^4) := by
  obtain ⟨s,hs,es⟩ := points n
  obtain ⟨t,ht,et⟩ := points (4*n)
  simp only [Nat.cast_mul,Nat.cast_ofNat] at ht
  have no : (n : ℤ)%2=1 := by omega
  let p : Q → Prop := fun x => x.1%2=0
  let r : Q → Prop := fun x => sum x%4=0
  have he : (t.filter p).card=s.card := by
    refine card_nbij' (div 2) (mul 2) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [mem_coe,mem_filter,p,ht] at hx
      rw [mem_coe,hs]
      have ho := parNorm x
      have h : mul 2 (div 2 x) = x := by
        simp only [mul,div]
        ext <;> simp <;> omega
      have d : norm (mul 2 (div 2 x)) = 4 * norm (div 2 x) := by unfold norm mul; ring
      rw [h] at d
      omega
    · intro x hx
      simp only [mem_coe,hs] at hx
      simp only [mem_coe,mem_filter,p,ht]
      refine ⟨?_,by simp [mul]⟩
      rw [← hx]; unfold norm mul; ring
    · intro x hx
      simp only [mem_coe,mem_filter,p,ht] at hx
      have ho := parNorm x
      simp only [mul,div]
      ext <;> simp <;> omega
    · intro x _
      simp [mul,div]
  let o := t.filter fun x => ¬p x
  have heq : (o.filter r).card=s.card := by
    symm
    refine card_bij (fun x _ => H x) ?_ ?_ ?_
    · intro x hx
      rw [hs] at hx
      have hv := parNorm x
      simp only [o, mem_filter, ht, nh, hx, true_and]
      simp only [p,r,H,sum]
      omega
    · intro x _ y _ e
      have he' := congrArg H e
      rw [hh,hh] at he'
      simp only [mul, Prod.mk.injEq] at he'
      ext <;> omega
    · intro y hy
      simp only [o, mem_filter,ht,p,r] at hy
      have ho := parNorm y
      have hd : mul 4 (div 4 (H y)) = H y := by
        unfold sum at hy
        simp only [mul,div,H,sum,Prod.mk.injEq]
        omega
      have h : H (div 4 (H y))=y := by
        have u : mul 4 (H (div 4 (H y)))=H (mul 4 (div 4 (H y))) := by
          simp only [mul,H,sum,Prod.mk.injEq]
          exact ⟨by ring,by ring,by ring,by ring⟩
        rw [hd,hh] at u
        generalize H (div 4 (H y)) = z at *
        simp only [mul, Prod.mk.injEq] at u
        ext <;> omega
      refine ⟨_, (hs _).2 ?_,h⟩
      have k := nh (div 4 (H y))
      rw [h] at k
      omega
  have hswt : (o.filter r).card=(o.filter (fun x => ¬r x)).card := by
    refine card_nbij' flip flip ?_ ?_ ?_ ?_
    · intro x hx
      simp only [mem_coe,o,mem_filter,ht,p,r,sum] at hx ⊢
      have hn' : norm (flip x) = norm x := by simp [norm,flip]
      rw [hn']
      simp only [flip]
      omega
    · intro x hx
      simp only [mem_coe,o,mem_filter,ht,p,r,sum] at hx ⊢
      have hn' : norm (flip x) = norm x := by simp [norm,flip]
      have ho := parNorm x
      rw [hn']
      simp only [flip]
      omega
    · intro x _; simp [flip]
    · intro x _; simp [flip]
  have ht' : (t.filter p).card + o.card = t.card :=
    filter_card_add_filter_neg_card_eq_card (s:=t) p
  have ho := filter_card_add_filter_neg_card_eq_card (s:=o) r
  rw [es,et]
  omega
end Had
end
end KS
