import KS.RepSet
namespace KS.Quad
open Finset
def reps (h m : ℕ) : Finset (ℕ × ℕ) :=
  (range (m+1) ×ˢ range (m+1)).filter fun p =>
    0<p.1 ∧ 0<p.2 ∧ p.1^2+h*p.2^2=m

lemma R_eq (h m : ℕ) : R h m = ((reps h m).card : ℤ) := by
  unfold reps
  rw [← sum_boole, sum_product]
  rfl

lemma mem_reps {h m x y : ℕ} (hh : 0 < h) :
    (x,y) ∈ reps h m ↔ 0<x ∧ 0<y ∧ x^2+h*y^2=m := by
  simp only [reps, mem_filter, mem_product, mem_range]
  refine ⟨And.right, ?_⟩
  rintro ⟨hx,hy,he⟩
  have h1 : x ≤ x^2 := by nlinarith
  have h2 : y ≤ y^2 := by nlinarith
  have h3 : y^2 ≤ h*y^2 := by nlinarith
  omega

lemma diag (h m : ℕ) (hh : 0<h) :
    ((triples h m).filter (fun p => p.2.1=p.2.2)).card = (reps h m).card := by
  have hh' : 0 < (h:ℤ) := by omega
  refine card_nbij' (fun p => (p.1.toNat,p.2.1.toNat))
    (fun p => ((p.1:ℤ),(p.2:ℤ),(p.2:ℤ))) ?_ ?_ ?_ ?_
  · rintro ⟨x,y,z⟩ hp
    simp only [mem_coe, mem_filter, mem_triples hh', Pos, form] at hp
    obtain ⟨⟨⟨hx,hy,_⟩,he⟩,rfl⟩ := hp
    rw [mem_coe, mem_reps hh]
    refine ⟨by dsimp; omega, by dsimp; omega, ?_⟩
    dsimp
    rw [mul_assoc, ← pow_two] at he
    zify
    simpa only [Int.toNat_of_nonneg hx.le,Int.toNat_of_nonneg hy.le] using he
  · rintro ⟨x,y⟩ hp
    rw [mem_coe, mem_reps hh] at hp
    simp only [mem_coe, mem_filter, mem_triples hh', Pos, form]
    refine ⟨⟨⟨by omega,by omega,by omega⟩,?_⟩,trivial⟩
    rw [mul_assoc, ← pow_two]
    exact_mod_cast hp.2.2
  · rintro ⟨x,y,z⟩ hp
    simp only [mem_coe, mem_filter, mem_triples hh', Pos] at hp
    simp only [Prod.mk.injEq]
    omega
  · rintro ⟨x,y⟩ _
    simp
end KS.Quad
