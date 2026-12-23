import MST87.FullProjection
import MST87.Simplify

/-!
Maity–Saikia–Talukdar, Conjecture 8.7 (arXiv:2612.30124v1, p. 22).

Here t is the coefficient sequence of equation (1.2), as certified by
TT_clear. The proof passes through the dissection of t(72n+69) and a
separate 7-dissection of f₁¹⁴ f₃³. The finite progression test and
the Radu criterion do not enter this proof.
-/
namespace MST87
noncomputable section

namespace Seven
theorem seventh_dissection : Needed := by
  obtain ⟨a,b,r,t,ha,hb,hr,ht,he⟩ := project_top
  have step := simplify_rhs a b r t ha hb hr ht
  dsimp only at step
  apply of_red_section
  rw [step] at he
  exact he
end Seven

/-- All three arithmetic progressions, with no analytic or computational input. -/
theorem conjecture_8_7 (B n : ℕ) (hB : B=1365 ∨ B=2373 ∨ B=2877) :
    t (3528*n+B) ≡ 0 [ZMOD 512] :=
  Seven.all_of_section Seven.seventh_dissection B n hB

theorem all_three (n : ℕ) :
    t (3528*n+1365) ≡ 0 [ZMOD 512] ∧
    t (3528*n+2373) ≡ 0 [ZMOD 512] ∧
    t (3528*n+2877) ≡ 0 [ZMOD 512] :=
  ⟨conjecture_8_7 _ n (.inl rfl),conjecture_8_7 _ n (.inr (.inl rfl)),
    conjecture_8_7 _ n (.inr (.inr rfl))⟩

/-- The equivalent modulo-four assertion follows with no coefficient cutoff. -/
theorem short_all : ShortAll := equiv_seven.mp (fun B hB n => conjecture_8_7 B n hB)

end
end MST87
