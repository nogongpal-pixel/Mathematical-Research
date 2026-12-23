import KS.RepInv
import KS.RepAux

namespace KS.Quad
set_option maxHeartbeats 1300000

private lemma branch {x y z a h : ℤ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (ha : (a = 1 ∧ h = 4) ∨ (a = 2 ∧ h = 2))
    (hc : 2*y < x ∨ a*(x+z) < y ∨ (x < 2*y ∧ a*(y-x) < z)) :
    Valid a h (x,y,z) := by
  rcases ha with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases hc with hc|hc|⟨h₁,h₂⟩ <;>
    simp (disch := omega) only [Valid, zag, Pos, form, Prod.mk.injEq, if_pos, if_neg, and_true, true_and] <;>
    exact ⟨by omega, by ring, by omega, by omega⟩

lemma dynamics {p : Tri} {a h : ℤ}
    (hp : Pos p) (hc : (a=2 ∧ h=2 ∧ (form h p)%8=3) ∨
      (a=1 ∧ h=4 ∧ (form h p)%8=5)) : Valid a h p := by
  obtain ⟨x,y,z⟩ := p
  obtain ⟨hx,hy,hz⟩ := hp
  rcases hc with ⟨rfl,rfl,hw⟩ | ⟨rfl,rfl,hw⟩
  · obtain ⟨hx',hy',hz',hn⟩ := norm2 (x:=x) (y:=y) (z:=z) hw
    by_cases h : 2*x+z < 2*y ∧ y < 2*(x+z)
    · exact wedge hx hy hz h.1 h.2 hx' hy' hz' hn
    · exact branch hx hy hz (.inr ⟨rfl,rfl⟩) (by omega)
  · obtain ⟨ho,hn⟩ := norm4 (x:=x) (y:=y) (z:=z) hw
    exact branch hx hy hz (.inl ⟨rfl,rfl⟩) (by omega)
end KS.Quad
