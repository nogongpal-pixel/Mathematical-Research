/-
Model ID: GPT-6 (exact ID unavailable)
The full rank-one Schwartz space for the cubic Weil example.
The conclusions hold simultaneously for every choice of torus parameters.
-/
import LineFamilies
import StandardCubic

noncomputable section
namespace BKN.Five.Line

variable {g : F → ℂ} {θ : UnitDatum}

theorem vanish_at_origin (hg : IsLocallyConstant g)
    (hc : HasCompactSupport (act θ (restriction g))) : g 0 = 0 := by
  obtain ⟨_,b,hb⟩ := compact_bounds hc
  obtain ⟨a,ha⟩ := near_zero hg
  let z := uniformizer ^ (max a b + 1)
  have l : level z = max a b + 1 := level_prime _
  have v : g z = g 0 := ha z (by omega)
  by_contra hn
  have h : act θ (restriction g) z ≠ 0 := mul_ne_zero (θ z).ne_zero (v ▸ hn : g z ≠ 0)
  have := (hb z h).2
  omega


end BKN.Five.Line
namespace BKN.Five.Local.Standard
open Line

variable (τ : UnitDatum → LineChar)

/-- No constraints on τ are used for coherence in this example. -/
theorem coherent : Coherent (inverses τ) :=
  fun _ _ _ => by simp only [inverses,constant_one,Polynomial.eval_one]

theorem nonzero : Nonzero (inverses τ) :=
  fun _ _ => by simp only [inverses,constant_one,Polynomial.eval_one,ne_eq,one_ne_zero,not_false_eq_true]

theorem classification (f : Fˣ → ℂ) :
    FullSpace (inverses τ) f ↔ IsLocallyConstant f ∧ HasCompactSupport f :=
  (full_iff (coherent τ)).trans (unit_iff_compact (fun _ => constant_one _))

theorem affine_test {θ : UnitDatum} (hs : Line.smooth θ) {g : F → ℂ} (hg : IsLocallyConstant g)
    (hc : HasCompactSupport g) :
    FullSpace (inverses τ) (act θ (Line.restriction g)) ↔ g 0 = 0 :=
  (classification τ _).trans
    ⟨fun h => vanish_at_origin hg h.2, fun h =>
      ⟨(theta_lc hs).mul (hg.comp_continuous Units.continuous_val),
        (restrict_compact hc hg h).mul_left⟩⟩

theorem no_disc (θ : UnitDatum) : ¬ FullSpace (inverses τ) (input θ) :=
  fun h => disc_fails τ θ ⟨h.1,h.2.2.1.reg⟩

theorem verdict :
    (∀ f, FullSpace (inverses τ) f → ∀ h, IsLocallyConstant h →
      FullSpace (inverses τ) (Line.restriction h * f)) ∧
    ¬∃ θ, TwistInclusion {f | FullSpace (inverses τ) f} θ :=
  ⟨fun _ hf _ hh => full_locality (coherent τ) (nonzero τ) hf hh,
    fun ⟨θ,hθ⟩ => no_disc τ θ (hθ disc disc_lc disc_cc)⟩

end BKN.Five.Local.Standard
#print axioms BKN.Five.Local.Standard.classification
#print axioms BKN.Five.Local.Standard.affine_test
#print axioms BKN.Five.Local.Standard.no_disc
#print axioms BKN.Five.Local.Standard.verdict
