/-
Model ID: GPT-6 (exact ID unavailable)
Inverse polynomials over the complex numbers. We allow repetitions
of roots and use FTA also for clearing polynomials chosen locally.
-/
import SeriesBridge
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section
open Polynomial
namespace BKN.ComplexShell
open BKN.LocalFactors

theorem det_zero (l : List ℂˣ) : (det l).eval 0 = 1 :=
  List.rec (motive := fun k => (det k).eval 0 = 1) (by simp [det])
    (fun _ _ ih => by simp [det,line,ih]) l

theorem det_ne (l : List ℂˣ) : det l ≠ 0 :=
  fun e => one_ne_zero ((det_zero l).symm.trans
    ((congrArg (eval 0) e).trans eval_zero))

theorem line_eq (a : ℂˣ) : line a =
    C (-(a:ℂ)) * (X - C (a:ℂ)⁻¹) := by
  rw [line,mul_sub,←map_mul,neg_mul, mul_inv_cancel₀ a.ne_zero, map_neg, map_neg, map_one]
  ring

theorem rootLine (a : ℂˣ) : (line a).roots = {(a:ℂ)⁻¹} :=
  (congrArg roots (line_eq a)).trans
    ((roots_C_mul _ (neg_ne_zero.mpr a.ne_zero)).trans (roots_X_sub_C _))

theorem rootsCount (x : ℂˣ) : ∀ l,
    Multiset.count (x:ℂ)⁻¹ (det l).roots = count x l
  | [] => by simp [det,count]
  | a::l => by
    rw [det,roots_mul (det_ne (a::l)),rootLine,Multiset.count_add,
      Multiset.count_singleton,rootsCount x l,count,unitCount]
    simp [Units.val_inj]

theorem toCount (x : ℂˣ) : ∀ l, count x l = List.count x l
  | [] => rfl
  | a::l => by
    rw [count,unitCount,toCount x l,List.count_cons,Nat.add_comm]
    simp only [beq_iff_eq,show a = x ↔ x = a from eq_comm]

theorem detProduct : ∀ l, det l = (l.map line).prod
  | [] => rfl
  | a::l => congrArg (line a * ·) (detProduct l)

theorem det_iff (l k : List ℂˣ) : det l = det k ↔ ∀ x, count x l = count x k :=
  ⟨fun eq x => (rootsCount x l).symm.trans
      ((congrArg (fun p : Poly => Multiset.count (x:ℂ)⁻¹ p.roots) eq).trans (rootsCount x k)),
   fun e =>
    let h := (List.perm_iff_count (l₁ := l) (l₂ := k)).mpr
      (fun x => (toCount x l).symm.trans ((e x).trans (toCount x k)))
    (detProduct l).trans ((h.map line).prod_eq.trans (detProduct k).symm)⟩


theorem reciprocal (a : ℂˣ) :
    X - C (a:ℂ) = C (-(a:ℂ)) * line a⁻¹ := by
  rw [line_eq,Units.val_inv_eq_inv_val,inv_inv,←mul_assoc,←map_mul,neg_mul_neg,
    mul_inv_cancel₀ a.ne_zero,map_one,one_mul]

theorem splitList (l : Multiset ℂ) :
    ∃ (k : List ℂˣ) (c : ℂ) (n : ℕ), c ≠ 0 ∧
      (l.map (fun a => X - C a)).prod = C c * X ^ n * det k := by
  induction l using Multiset.induction_on with
  | empty => exact ⟨[],1,0,one_ne_zero,by simp [det]⟩
  | cons a l ih =>
    obtain ⟨k,c,n,hc,e⟩ := ih
    rw [Multiset.map_cons,Multiset.prod_cons,e]
    by_cases ha : a = 0
    · refine ⟨k,c,n+1,hc,?_⟩
      rw [ha,map_zero,sub_zero,pow_succ]
      ring
    let b := Units.mk0 a ha
    refine ⟨b⁻¹::k,-a*c,n,mul_ne_zero (neg_ne_zero.mpr ha) hc,?_⟩
    rw [show X - C a = _ from reciprocal b, map_mul,det]
    change Polynomial.C (-a) * line b⁻¹ * _ = _
    ring

theorem splitPoly (p : Poly) (h : p ≠ 0) :
    ∃ (k : List ℂˣ) (c : ℂ) (n : ℕ), c ≠ 0 ∧ p = C c * X ^ n * det k := by
  obtain ⟨k,c,n,hc,e⟩ := splitList p.roots
  refine ⟨k,p.leadingCoeff*c,n,mul_ne_zero (leadingCoeff_ne_zero.mpr h) hc,?_⟩
  calc
    p = _ := eq_prod_roots_of_splits_id (IsAlgClosed.splits p)
    _ = _ := by
      rw [e,map_mul]
      ring

theorem strip {c : ℂ} (hc : c ≠ 0) {n : ℕ} {D : Poly} {u : Series}
    (h : Clears (C c * X ^ n * D) u) : Clears D u := by
  obtain ⟨p,hp⟩ := h
  rw [Polynomial.coe_mul, Polynomial.coe_mul,Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_X, mul_assoc, mul_assoc] at hp
  let f : ℕ → ℂ := fun i => PowerSeries.coeff i ((D:Series) * u)
  have hf : ops.Ends f := by
    refine ⟨p.natDegree+1,fun i => ?_⟩
    have z := congrArg (PowerSeries.coeff (i+(p.natDegree+1)+n)) hp
    rw [PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow_mul,Polynomial.coeff_coe,coeff_eq_zero_of_natDegree_lt (show p.natDegree < i+(p.natDegree+1)+n by omega)] at z
    exact (mul_eq_zero.mp z).resolve_left hc
  obtain ⟨P,e⟩ := (ends f).mp hf
  exact ⟨P, (PowerSeries.ext fun i => (PowerSeries.coeff_mk i f).symm).trans e⟩

theorem rational_iff (f : ℕ → ℂ) :
    factors.Rational f ↔ ∃ D : Poly, D ≠ 0 ∧ Clears D (gen f) :=
  ⟨fun ⟨l,hl⟩ => ⟨det l,det_ne l,(clear_iff l f).mp hl⟩,
   fun ⟨p,hp,c⟩ =>
    let ⟨k,_a,_n,ha,e⟩ := splitPoly p hp
    ⟨k,(clear_iff k f).mpr (strip ha (e ▸ c))⟩⟩

theorem noLine (x a : ℂˣ) : eval (x:ℂ)⁻¹ (line a) ≠ 0 ↔ a ≠ x := by
  rw [line_eq,eval_mul,eval_C,eval_sub,eval_X,eval_C]
  simp [sub_ne_zero, Units.val_inj, ne_comm]

theorem misses (x : ℂˣ) : ∀ l, eval (x:ℂ)⁻¹ (det l) ≠ 0 ↔ ∀ a, a ∈ l → a ≠ x
  | [] => by simp [det]
  | a::l => by
    rw [det, eval_mul,mul_ne_zero_iff,noLine,misses x l]
    simp

/-- A pole is removable when a polynomial nonvanishing at the chosen
point takes the formal series to a polynomial. -/
def Regular (u : Series) (a : ℂ) :=
  ∃ D : Poly, eval a D ≠ 0 ∧ Clears D u

theorem regular_iff (f : ℕ → ℂ) (x : ℂˣ) :
    factors.Regular f x ↔ Regular (gen f) (x:ℂ)⁻¹ := by
  constructor
  · rintro ⟨l,h,c⟩
    exact ⟨det l,(misses x l).mpr h,(clear_iff l f).mp c⟩
  rintro ⟨p,z,c⟩
  have hp : p ≠ 0 := fun t => z ((congrArg (eval (x:ℂ)⁻¹) t).trans eval_zero)
  obtain ⟨k,a,n,ha,e⟩ := splitPoly p hp
  refine ⟨k,(misses x k).mp ?_,(clear_iff k f).mpr (strip ha (e ▸ c))⟩
  rw [e,eval_mul] at z
  exact (mul_ne_zero_iff.mp z).2

theorem finite {u : Series} (r : ∃ D : Poly, D ≠ 0 ∧ Clears D u)
    (reg : ∀ z : ℂ, z ≠ 0 → Regular u z) : ∃ P : Poly, u = P :=
  let f := fun n => PowerSeries.coeff n u
  let e : u = gen f := PowerSeries.ext (fun n => (PowerSeries.coeff_mk n f).symm)
  let rat := (rational_iff f).mpr (e ▸ r)
  let off := fun x : ℂˣ => (regular_iff f x).mpr (e ▸ reg _ (inv_ne_zero x.ne_zero))
  let ⟨p,hp⟩ := (ends f).mp (factors.finite rat off)
  ⟨p,e.trans hp⟩

theorem gammaClears {q : ℝ} (h : 1 < q) (l : List (StringBlock ℂˣ)) (u : Series)
    (eq : (det ((scale h).base l) : Series) * u =
      (det (((scale h).base l).map (prime h * ·)) : Series)) :
    (det (Scale.den l) : Series) * u = (det ((scale h).num l) : Series) :=
  let f := fun n => PowerSeries.coeff n u
  let e : u = gen f := PowerSeries.ext (fun n => (PowerSeries.coeff_mk n f).symm)
  let first := (gammaEquation ((scale h).base l) _ f).mp
    ((congrArg ((det ((scale h).base l) : Series) * ·) e.symm).trans eq)
  let second := (scale h).reduce euler l f euler.delta (fun n => (first n).trans
    (congrArg (fun r => factors.multiply r euler.delta n) ((scale h).diag l)))
  (congrArg ((det (Scale.den l) : Series) * ·) e).trans
    ((gammaEquation _ _ f).mpr second)

end BKN.ComplexShell

#print axioms BKN.ComplexShell.det_iff
#print axioms BKN.ComplexShell.rational_iff
#print axioms BKN.ComplexShell.regular_iff
#print axioms BKN.ComplexShell.finite
#print axioms BKN.ComplexShell.gammaClears
