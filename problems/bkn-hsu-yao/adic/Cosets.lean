/-
Model ID: GPT-6 (exact ID unavailable)
Integrate a right-invariant function by counting the compact cosets
in a chart. The parameter fibers are open and have a common volume.
-/
import GroupTest

noncomputable section
namespace BKN.Five
open MeasureTheory Filter Topology Metric TopologicalSpace
local instance : MeasurableSpace F := borel F
local instance : BorelSpace F := ⟨rfl⟩

lemma kOne : K 1 := by
  have h : atMost (1 : SL) 0 := by
    intro i j
    by_cases e : i = j <;> simp [e]
  have hg : good (1 : SL) := ⟨h,by rw [inv_one]; exact h⟩
  exact ⟨by change ‖(1:F)‖ = 1; simp,hg,hg⟩

lemma kInv (x : G) (h : K x) : K x⁻¹ := by
  have hi (A : SL) (a : good A) : good A⁻¹ := ⟨a.2, by rw [inv_inv]; exact a.1⟩
  exact ⟨by rw [Prod.fst_inv, Units.val_inv_eq_inv_val, norm_inv, h.1, inv_one],
    hi _ h.2.1,hi _ h.2.2⟩

lemma kMul {x y : G} (h : K x) (j : K y) : K (x*y) := by
  have hm {A B : SL} (a : good A) (b : good B) : good (A*B) :=
    ⟨(atMost_left a _ _).mpr b.1, by
      rw [mul_inv_rev]
      exact (atMost_right (kInv ((1:Fˣ),A,A) ⟨by simp,a,a⟩).2.1 _ _).mpr b.2⟩
  exact ⟨by simp only [Prod.fst_mul, Units.val_mul, norm_mul, h.1, j.1, one_mul],
    hm h.2.1 j.2.1,hm h.2.2 j.2.2⟩

def cell (x : G) : Set G := {g | K (x⁻¹*g)}

lemma cell_overlap {x y g : G} (hx : g ∈ cell x) (hy : g ∈ cell y) : K (x⁻¹*y) := by
  have h := kMul (x := x⁻¹*g) (y := (y⁻¹*g)⁻¹) hx (kInv _ hy)
  simpa only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] using h

lemma cell_step {x y g : G} (h : K (x⁻¹*y)) (hg : g ∈ cell y) : g ∈ cell x := by
  have he := kMul (x := x⁻¹*y) (y := y⁻¹*g) h hg
  simpa only [cell, Set.mem_setOf_eq, mul_assoc, mul_inv_cancel_left] using he

lemma const_cell {r : G → ℂ} (hr : ∀ g k, K k → r (g*k) = r g) {x g : G}
    (hg : g ∈ cell x) : r g = r x := by
  simpa only [mul_inv_cancel_left] using hr x (x⁻¹*g) hg

abbrev Plane := F × F

def chart (s : Plane → G) : Set G := {g | ∃ p, g ∈ cell (s p)}

def panelSetoid (s : Plane → G) : Setoid Plane where
  r p q := K ((s p)⁻¹ * s q)
  iseqv := ⟨fun p => by rw [inv_mul_cancel]; exact kOne,
    fun {_ _} h => by simpa only [mul_inv_rev, inv_inv] using kInv _ h,
    fun {_ _ _} h hg => cell_step h hg⟩

abbrev Panels (s : Plane → G) := Quotient (panelSetoid s)

def panel (s : Plane → G) (c : Panels s) : Set Plane := {p | K ((s c.out)⁻¹ * s p)}

def panelCell (s : Plane → G) (c : Panels s) := cell (s c.out)

lemma panel_iff (s : Plane → G) (c : Panels s) (p : Plane) :
    p ∈ panel s c ↔ c = Quotient.mk (panelSetoid s) p := by
  change @Setoid.r _ (panelSetoid s) c.out p ↔ _
  exact ⟨fun h => c.out_eq.symm.trans (Quotient.sound h),
    fun h => Quotient.exact (c.out_eq.trans h)⟩

lemma panel_disjoint (s : Plane → G) :
    Pairwise (Function.onFun Disjoint (panel s)) :=
  fun a b h => Set.disjoint_left.mpr fun p ha hb =>
    h (((panel_iff s a p).mp ha).trans ((panel_iff s b p).mp hb).symm)

lemma cells_disjoint (s : Plane → G) :
    Pairwise (Function.onFun Disjoint (panelCell s)) :=
  fun a b h => Set.disjoint_left.mpr fun _ ha hb =>
    h (((panel_iff s a b.out).mp (cell_overlap (x := s a.out) (y := s b.out) ha hb)).trans
      b.out_eq)

lemma panels_cover (s : Plane → G) : (⋃ c, panel s c) = Set.univ :=
  Set.eq_univ_of_forall fun p => Set.mem_iUnion.mpr ⟨_,(panel_iff s _ p).mpr rfl⟩

lemma cells_cover (s : Plane → G) : (⋃ c, panelCell s c) = chart s := by
  ext g
  constructor
  · intro h
    obtain ⟨c,hc⟩ := Set.mem_iUnion.mp h
    exact ⟨c.out,hc⟩
  · rintro ⟨p,hp⟩
    let c := Quotient.mk (panelSetoid s) p
    exact Set.mem_iUnion.mpr ⟨c,cell_step (x := s c.out) (y := s p)
      ((panel_iff s c p).mpr rfl) hp⟩

theorem panels_countable (s : Plane → G)
    (ho : ∀ p, IsOpen {p' | K ((s p)⁻¹ * s p')}) : Countable (Panels s) :=
  (panel_disjoint s).countable_of_isOpen_disjoint (fun c => ho c.out)
    (fun c => ⟨c.out,(panel_iff s c _).mpr c.out_eq.symm⟩)

variable [MeasurableSpace G] [MeasurableMul G]

lemma cell_measurable (h : MeasurableSet {g | K g}) (x : G) : MeasurableSet (cell x) :=
  (measurable_const_mul x⁻¹) h

lemma chart_measurable (h : MeasurableSet {g | K g}) (s : Plane → G)
    (ho : ∀ p, IsOpen {p' | K ((s p)⁻¹ * s p')}) : MeasurableSet (chart s) := by
  letI := panels_countable s ho
  rw [← cells_cover]
  exact MeasurableSet.iUnion fun c => cell_measurable h (s c.out)

variable (dg : Measure G) [dg.IsMulLeftInvariant]

lemma cell_mass (mass : dg {g | K g} = 1) (x : G) : dg.real (cell x) = 1 := by
  rw [measureReal_def]
  rw [show dg (cell x) = dg {g | K g} from measure_preimage_mul dg x⁻¹ {g | K g},
    mass, ENNReal.toReal_one]


/-- The parameter integral equals a common cell volume times the group integral. -/
theorem chart_integral (hK : MeasurableSet {g | K g}) (mass : dg {g | K g} = 1)
    (s : Plane → G) (ho : ∀ p, IsOpen {p' | K ((s p)⁻¹ * s p')})
    (v : ℝ) (hv : v ≠ 0) (hvol : ∀ p, μ.real {p' | K ((s p)⁻¹ * s p')} = v)
    (r : G → ℂ) (hi : Integrable r dg) (hr : ∀ g k, K k → r (g*k) = r g) :
    (∫ p, r (s p) ∂μ) = (v:ℂ) * ∫ g in chart s, r g ∂dg := by
  letI := panels_countable s ho
  have mc (c : Panels s) : MeasurableSet (panelCell s c) := cell_measurable hK _
  have mp (c : Panels s) : MeasurableSet (panel s c) := (ho c.out).measurableSet
  have cp (c : Panels s) : Set.EqOn (fun p => r (s p)) (fun _ => r (s c.out)) (panel s c) :=
    fun p h => const_cell hr (x := s c.out) (g := s p) h
  have cc (c : Panels s) : Set.EqOn r (fun _ => r (s c.out)) (panelCell s c) :=
    fun _ h => const_cell hr h
  have vp (c : Panels s) : μ.real (panel s c) = v := hvol c.out
  have vc (c : Panels s) : dg.real (panelCell s c) = 1 := cell_mass dg mass _
  have ip (c : Panels s) : IntegrableOn (fun p => r (s p)) (panel s c) μ := by
    have ne : μ (panel s c) ≠ ⊤ := by
      intro h
      apply hv
      rw [← vp c, measureReal_def, h, ENNReal.toReal_top]
    exact (integrableOn_const (C := r (s c.out)) ne).congr_fun (cp c).symm (mp c)
  have hn := (hasSum_integral_iUnion mc (cells_disjoint s)
    hi.norm.integrableOn).summable.mul_left v
  have hp : Summable fun c => ∫ p in panel s c, ‖r (s p)‖ ∂μ := by
    refine hn.congr fun c => ?_
    have hn₁ : Set.EqOn (fun g => ‖r g‖) (fun _ => ‖r (s c.out)‖) (panelCell s c) :=
      fun g h => congrArg norm (cc c h)
    have hn₂ : Set.EqOn (fun p => ‖r (s p)‖) (fun _ => ‖r (s c.out)‖) (panel s c) :=
      fun p h => congrArg norm (cp c h)
    rw [setIntegral_congr_fun (mc c) hn₁, setIntegral_congr_fun (mp c) hn₂,
      setIntegral_const, setIntegral_const, vc c, vp c, one_smul, smul_eq_mul]
  have hh := hasSum_integral_iUnion mp (panel_disjoint s)
    (integrableOn_iUnion_of_summable_integral_norm ip hp)
  rw [panels_cover, Measure.restrict_univ] at hh
  have ha := HasSum.mul_left (v:ℂ) (hasSum_integral_iUnion mc (cells_disjoint s) hi.integrableOn)
  rw [cells_cover] at ha
  apply hh.unique
  refine ha.congr_fun fun c => ?_
  rw [setIntegral_congr_fun (mc c) (cc c), setIntegral_congr_fun (mp c) (cp c),
    setIntegral_const, setIntegral_const, vc c, vp c, one_smul, Complex.real_smul]

end BKN.Five
#print axioms BKN.Five.chart_integral
