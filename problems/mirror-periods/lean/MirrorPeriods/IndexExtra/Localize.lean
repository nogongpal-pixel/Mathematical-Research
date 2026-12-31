module

public import MirrorPeriods.IndexExtra.Hartogs
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Algebraic regular functions on the open cone
-/

@[expose] public section
namespace MirrorPeriods.Index

open IsLocalization

variable {n : ℕ}

abbrev TorusRing (n : ℕ) := Localization.Away (totalProduct n)
abbrev OpenRing (i : Coord n) := Localization.Away (chartProduct i)

theorem chart_unit (i : Coord n) :
    IsUnit (algebraMap (ConeRing n) (TorusRing n) (chartProduct i)) := by
  apply isUnit_of_mul_isUnit_right (x := algebraMap _ _ (variableClass i))
  rw [← map_mul,chart_mul]
  exact Away.algebraMap_isUnit _

noncomputable def restrictTorus (i : Coord n) : OpenRing i →+* TorusRing n :=
  Away.lift _ (chart_unit i)

theorem restrict_class (i : Coord n) (a : ConeRing n) :
    restrictTorus i (algebraMap (ConeRing n) (OpenRing i) a) =
      algebraMap (ConeRing n) (TorusRing n) a :=
  Away.lift_eq _ (chart_unit i) _

theorem torus_eq {a b : ConeRing n} :
    algebraMap (ConeRing n) (TorusRing n) a = algebraMap (ConeRing n) (TorusRing n) b ↔
      ∃ k : ℕ, totalProduct n ^ k * a = totalProduct n ^ k * b := by
  rw [IsLocalization.eq_iff_exists (Submonoid.powers (totalProduct n))]
  constructor
  · rintro ⟨⟨c,⟨k,rfl⟩⟩,hk⟩
    exact ⟨k,hk⟩
  rintro ⟨k,hk⟩
  exact ⟨⟨_,⟨k,rfl⟩⟩,hk⟩

/-- Functions in the actual principal localizations agreeing on the overlaps.
For distinct coordinates the common open of two charts is D(P). -/
structure RegularSection (n : ℕ) where
  localFn : ∀ i : Coord n, OpenRing i
  agree : ∀ i j, restrictTorus i (localFn i) = restrictTorus j (localFn j)

noncomputable def restrictCone (a : ConeRing n) : RegularSection n where
  localFn _ := algebraMap _ _ a
  agree i j := (restrict_class i a).trans (restrict_class j a).symm

theorem RegularSection.fractions (s : RegularSection n) :
    ∃ f : ChartSection n, ∀ i,
      s.localFn i * (algebraMap (ConeRing n) (OpenRing i) (chartProduct i)) ^ f.pole i =
        algebraMap (ConeRing n) (OpenRing i) (f.num i) := by
  obtain ⟨m,hm⟩ := Classical.axiomOfChoice (fun i => Away.surj (chartProduct i) (s.localFn i))
  obtain ⟨a,ha⟩ := Classical.axiomOfChoice hm
  refine ⟨⟨m,a,?_⟩,ha⟩
  intro i j
  apply torus_eq.mp
  have h (k : Coord n) := congrArg (restrictTorus k) (ha k)
  simp only [map_mul,map_pow,restrict_class] at h
  rw [map_mul,map_mul,← h i,← h j,s.agree i j,map_pow,map_pow]
  ring

theorem RegularSection.global (s : RegularSection n) (hn : 2 ≤ n) :
    ∃! a : ConeRing n, ∀ i,
      s.localFn i = algebraMap (ConeRing n) (OpenRing i) a := by
  obtain ⟨f,hf⟩ := s.fractions
  obtain ⟨a,ha⟩ := f.extend hn
  have he (i : Coord n) : s.localFn i = algebraMap (ConeRing n) (OpenRing i) a := by
    apply ((Away.algebraMap_isUnit (S := OpenRing i) (chartProduct i)).pow (f.pole i)).mul_left_inj.mp
    rw [hf i,ha i,map_mul,map_pow,mul_comm]
  refine ⟨a,he,?_⟩
  intro b hb
  let i : Coord n := .inr (firstSlot n)
  have h := congrArg (restrictTorus i) ((hb i).symm.trans (he i))
  rw [restrict_class,restrict_class] at h
  obtain ⟨k,hk⟩ := torus_eq.mp h
  exact (total_regular hn).pow k hk

end MirrorPeriods.Index
