/-
Model ID: GPT-6 (exact ID unavailable)
Unipotent Haar integrals in the minimal-Levi test of CentralTwist.md.
-/
import Imports

noncomputable section
open MeasureTheory TopologicalSpace Metric
namespace BKN.Five

scoped instance prime : Fact (Nat.Prime 5) := ⟨by decide⟩
abbrev F := ℚ_[5]
local instance : MeasurableSpace F := borel F
local instance : BorelSpace F := ⟨rfl⟩

def unitBall : PositiveCompacts F :=
  ⟨⟨closedBall 0 1, isCompact_closedBall _ _⟩,
    0, mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ zero_lt_one)⟩

def box : PositiveCompacts (F × F) := unitBall.prod unitBall

def μ : Measure (F × F) := Measure.addHaarMeasure box

/-- The three possibly nonzero entries of U(x) diag(5^m,5^(-m)). -/
def bounded (m : ℤ) (x : F) (i : ℕ) : Prop :=
  ‖(5:F) ^ m‖ ≤ (5:ℝ)^i ∧ ‖(5:F) ^ (-m)‖ ≤ (5:ℝ)^i ∧
  ‖x * (5:F) ^ (-m)‖ ≤ (5:ℝ)^i

def domain (d : ℕ) (m n : ℤ) : Set (F × F) :=
  {p | ∃ i j : ℕ, 2*i+j ≤ 2*d ∧ bounded m p.1 i ∧ bounded n p.2 j}

def mass (d : ℕ) (m n : ℤ) : ℝ :=
  ∫ p, (domain d m n).indicator 1 p ∂μ

lemma diagonal (m : ℕ) : ‖(5:F) ^ (-(m:ℤ))‖ = (5:ℝ)^m := by
  simpa only [Nat.cast_ofNat, neg_neg, zpow_natCast] using Padic.norm_p_zpow (p := 5) (-(m:ℤ))

lemma lower {m i : ℕ} {x : F} (h : bounded m x i) : m ≤ i :=
  (pow_le_pow_iff_right₀ (show (1:ℝ) < 5 by norm_num)).mp
    ((diagonal m).symm.le.trans h.2.1)

lemma sharp (m : ℕ) (x : F) : bounded m x m ↔ ‖x‖ ≤ 1 :=
  let large : (0:ℝ) < 5^m := pow_pos (by norm_num) m
  let small : ‖(5:F) ^ (m:ℤ)‖ ≤ (5:ℝ)^m :=
    calc
      _ = ‖(5:F)‖^m := (congrArg (fun t : F => ‖t‖) (zpow_natCast (5:F) m)).trans (norm_pow _ _)
      _ ≤ 1 := pow_le_one₀ (norm_nonneg _) (by simpa only [Nat.cast_ofNat] using (Padic.norm_p_lt_one (p := 5)).le)
      _ ≤ _ := one_le_pow₀ (by norm_num)
  let mul : ‖x * (5:F)^(-(m:ℤ))‖ = ‖x‖ * (5:ℝ)^m :=
    (norm_mul _ _).trans (congrArg (‖x‖ * ·) (diagonal m))
  ⟨fun h => (mul_le_iff_le_one_left large).mp (mul.symm.le.trans h.2.2),
   fun h => ⟨small, (diagonal m).le, mul.le.trans ((mul_le_iff_le_one_left large).mpr h)⟩⟩

lemma inBox (p : F × F) : p ∈ (box : Set (F × F)) ↔ ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1 :=
  let hb (x : F) : x ∈ (unitBall : Set F) ↔ ‖x‖ ≤ 1 :=
    (mem_closedBall (y := x) (x := (0:F)) (ε := 1)).trans
      (by simp only [dist_zero_right])
  Set.mem_prod.trans (and_congr (hb p.1) (hb p.2))

theorem boundaryDomain (d m n : ℕ) (e : 2*m+n = 2*d) :
    domain d m n = (box : Set (F × F)) :=
  Set.ext fun p =>
    Iff.trans (b := ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1)
      ⟨fun ⟨i, j, hij, hx, hy⟩ =>
        let hmi := lower hx
        let hnj := lower hy
        let ei : i = m := by omega
        let ej : j = n := by omega
        ⟨(sharp m p.1).mp (ei ▸ hx), (sharp n p.2).mp (ej ▸ hy)⟩,
       fun h => ⟨m,n,e.le,(sharp m p.1).mpr h.1,(sharp n p.2).mpr h.2⟩⟩
      (inBox p).symm

lemma compactPart (m : ℤ) (i : ℕ) : IsCompact {x : F | bounded m x i} :=
  let t := (5:F) ^ (-m)
  let c := (5:ℝ)^i
  let ht : 0 < ‖t‖ := norm_pos_iff.mpr (zpow_ne_zero _ (by norm_num))
  Decidable.byCases (p := ‖(5:F)^m‖ ≤ c ∧ ‖t‖ ≤ c)
    (fun h =>
      let eq : {x : F | bounded m x i} = closedBall 0 (c/‖t‖) :=
        Set.ext fun x =>
          let hx : x ∈ closedBall 0 (c/‖t‖) ↔ ‖x*t‖ ≤ c := by
            rw [mem_closedBall, dist_zero_right, le_div_iff₀ ht, norm_mul]
          Iff.intro (fun e => hx.mpr e.2.2) (fun e => ⟨h.1,h.2,hx.mp e⟩)
      eq.symm ▸ isCompact_closedBall _ _)
    (fun h =>
      let eq : {x : F | bounded m x i} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr (fun _ e => h ⟨e.1,e.2.1⟩)
      eq.symm ▸ isCompact_empty)

theorem compactDomain (d : ℕ) (m n : ℤ) : IsCompact (domain d m n) :=
  let idx := {v : ℕ × ℕ | 2*v.1+v.2 ≤ 2*d}
  let fin : idx.Finite := ((Set.finite_le_nat d).prod (Set.finite_le_nat (2*d))).subset
    (fun v h => let h' : 2*v.1+v.2 ≤ 2*d := h
                ⟨show v.1 ≤ d by omega, show v.2 ≤ 2*d by omega⟩)
  let rect := fun v : ℕ × ℕ => {x | bounded m x v.1} ×ˢ {y | bounded n y v.2}
  let eq : domain d m n = ⋃ v ∈ idx, rect v :=
    Set.ext fun p =>
      Iff.intro
        (fun ⟨i,j,h,hx,hy⟩ => Set.mem_iUnion.mpr ⟨(i,j), Set.mem_iUnion.mpr ⟨h,hx,hy⟩⟩)
        (fun e =>
          let ⟨v,hv⟩ := Set.mem_iUnion.mp e
          let ⟨h,hp⟩ := Set.mem_iUnion.mp hv
          ⟨v.1,v.2,h,hp.1,hp.2⟩)
  eq.symm ▸ fin.isCompact_biUnion (f := rect) (fun v _ =>
    (compactPart m v.1).prod (compactPart n v.2))

theorem integrable (d : ℕ) (m n : ℤ) :
    Integrable ((domain d m n).indicator (fun _ => (1 : ℝ))) μ :=
  (integrable_indicator_iff (compactDomain d m n).measurableSet).mpr
    (integrableOn_const ((compactDomain d m n).measure_lt_top (μ := Measure.addHaarMeasure box)).ne)

lemma diagonalInt (m : ℤ) : ‖(5:F) ^ m‖ = (5:ℝ)^(-m) := by
  simpa only [Nat.cast_ofNat] using Padic.norm_p_zpow (p := 5) m

lemma absBound {m : ℤ} {i : ℕ} {x : F} (h : bounded m x i) : m.natAbs ≤ i :=
  let ht : (1:ℝ) < 5 := by norm_num
  let h₁ : -m ≤ (i:ℤ) := (zpow_le_zpow_iff_right₀ ht).mp
    ((diagonalInt m).symm.le.trans (h.1.trans (zpow_natCast _ i).symm.le))
  let h₂ : - -m ≤ (i:ℤ) := (zpow_le_zpow_iff_right₀ ht).mp
    ((diagonalInt (-m)).symm.le.trans (h.2.1.trans (zpow_natCast _ i).symm.le))
  show m.natAbs ≤ i by omega

theorem outside (d : ℕ) (m n : ℤ) (e : 2*d < 2*m.natAbs+n.natAbs) :
    mass d m n = 0 :=
  let eq : domain d m n = ∅ := Set.eq_empty_iff_forall_notMem.mpr
    (fun _ ⟨_,_,h,hx,hy⟩ => (Nat.not_le_of_gt e)
      (Bounds.support h (absBound hx) (absBound hy)))
  show mass d m n = 0 by simp [mass, eq]

theorem boundaryMass (d m n : ℕ) (e : 2*m+n = 2*d) : mass d m n = 1 :=
  (congrArg (fun S : Set (F × F) => ∫ p, S.indicator 1 p ∂μ) (boundaryDomain d m n e)).trans
    ((integral_indicator_one box.isCompact.measurableSet).trans
      ((congrArg ENNReal.toReal (Measure.addHaarMeasure_self (K₀ := box))).trans ENNReal.toReal_one))
end BKN.Five
#print axioms BKN.Five.boundaryMass
