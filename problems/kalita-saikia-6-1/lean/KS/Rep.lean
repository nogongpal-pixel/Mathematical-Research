import KS.RepDiag
import KS.RepFix
import KS.RepRegions

namespace KS
open Finset Quad

/-! The parity of the two binary representation counts is obtained by
counting the fixed points of two involutions on the same finite set.
The map exchanging y and z picks out the representations. The piecewise
map in RepInv picks out the complementary pairs of divisors. -/

private lemma parity_rep {h m : ℕ} {a : ℤ}
    (hc : (a=2 ∧ h=2 ∧ m%8=3) ∨ (a=1 ∧ h=4 ∧ m%8=5)) :
    4 ∣ (2 * R h m - tau m) := by
  have hh : 0 < h := by omega
  have hh' : 0 < (h:ℤ) := by omega
  have hm : Good m := by unfold Good; omega
  let f : Tri → Tri := fun p => (p.1,p.2.2,p.2.1)
  have hf : ∀ p ∈ triples h m, f p ∈ triples h m := by
    rintro ⟨x,y,z⟩ hp
    simp only [mem_triples hh', Pos, f, form] at hp ⊢
    exact ⟨⟨hp.1.1,hp.1.2.2,hp.1.2.1⟩, by rw [← hp.2]; ring⟩
  have ha := parity (triples h m) f (fun p => p.2.1=p.2.2) hf
    (fun _ _ => rfl) (by
      rintro ⟨x,y,z⟩ _
      simp only [f, Prod.mk.injEq, true_and]
      omega)
  have hd (p : Tri) (hp : p ∈ triples h m) : Valid a h p := by
    obtain ⟨hp,he⟩ := (mem_triples hh').mp hp
    apply dynamics hp
    rw [he]
    omega
  have hb := parity (triples h m) (zag a) (fun p => p.1=p.2.1)
    (fun p hp => (mem_triples hh').mpr
      ⟨(hd p hp).1,(hd p hp).2.1.trans ((mem_triples hh').mp hp).2⟩)
    (fun p hp => (hd p hp).2.2.1) (fun p hp => (hd p hp).2.2.2)
  rw [diag h m hh] at ha
  rw [fixed (h:=(h:ℤ)) (m:=m) (by omega)] at hb
  rw [R_eq, pairs_tau hm]
  omega

theorem rep2 {m : ℕ} (hm : m%8=3) : 4 ∣ (2*R 2 m - tau m) :=
  parity_rep (a:=2) (.inl ⟨rfl,rfl,hm⟩)

theorem rep4 {m : ℕ} (hm : m%8=5) : 4 ∣ (2*R 4 m - tau m) :=
  parity_rep (a:=1) (.inr ⟨rfl,rfl,hm⟩)

end KS
