import KS.RepPairs

namespace KS.Quad
open Finset

lemma fixed {h : ℤ} {m : ℕ} (hh : (h=2 ∧ m%8=3) ∨ (h=4 ∧ m%8=5)) :
    ((triples h m).filter fun p => p.1=p.2.1).card = (pairs m).card := by
  have hpos : 0 < h := by omega
  have hm : m ≠ 0 := by omega
  refine card_bij (fun p _ => (p.1.toNat,(p.1 + h*p.2.2).toNat)) ?_ ?_ ?_
  · rintro ⟨x,y,z⟩ hp
    simp only [mem_filter, mem_triples hpos, Pos, form] at hp
    obtain ⟨⟨⟨hx,_,hz⟩,he⟩,rfl⟩ := hp
    have ht := mul_pos hpos hz
    simp only [pairs, mem_filter, Nat.mem_divisorsAntidiagonal]
    refine ⟨⟨?_,hm⟩,by omega⟩
    zify
    rw [Int.toNat_of_nonneg hx.le, Int.toNat_of_nonneg (by omega), ← he]
    ring
  · rintro ⟨x,y,z⟩ hp ⟨x',y',z'⟩ hp' he
    simp only [mem_filter, mem_triples hpos, Pos, form] at hp hp'
    obtain ⟨⟨⟨hx,_,hz⟩,_⟩,rfl⟩ := hp
    obtain ⟨⟨⟨hx',_,hz'⟩,_⟩,rfl⟩ := hp'
    have ht := mul_pos hpos hz
    have ht' := mul_pos hpos hz'
    simp only [Prod.mk.injEq] at he ⊢
    have ez : z=z' := mul_left_cancel₀ hpos.ne' (by omega)
    omega
  · rintro ⟨d,b⟩ hp
    simp only [pairs, mem_filter, Nat.mem_divisorsAntidiagonal] at hp
    obtain ⟨⟨he,_⟩,hlt⟩ := hp
    have he' : (d:ℤ)*b=m := by exact_mod_cast he
    have hd : 0 < (d:ℤ) := by
      have : d ≠ 0 := fun h => hm (he.symm.trans (by simp [h]))
      omega
    obtain ⟨z,hz,hb⟩ := paired_congr hh he' (by omega)
    refine ⟨((d:ℤ),(d:ℤ),z), ?_, ?_⟩
    · simp only [mem_filter, mem_triples hpos, Pos, form]
      refine ⟨⟨⟨hd,hd,hz⟩,?_⟩,trivial⟩
      rw [← he',hb]
      ring
    · simp only [Prod.mk.injEq]
      omega
end KS.Quad
