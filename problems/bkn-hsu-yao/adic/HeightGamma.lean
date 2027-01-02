/-
Model ID: GPT-6 (exact ID unavailable)
Zero height in the full diagonal determinant ratio, coefficientwise
in two formal variables, with arbitrary multiplicities.
-/
import PolyRoots
import Mathlib.RingTheory.PowerSeries.Inverse

noncomputable section
open Polynomial
namespace BKN.ComplexShell
open BKN.LocalFactors

abbrev DoubleSeries := PowerSeries Series
abbrev Weighted := ℂˣ × ℕ

def constant : DoubleSeries →+* Series :=
  PowerSeries.map PowerSeries.constantCoeff

def liftLine (x : Weighted) : DoubleSeries :=
  1 - PowerSeries.C (PowerSeries.C (x.1:ℂ) * PowerSeries.X ^ x.2) * PowerSeries.X

def liftDet : List Weighted → DoubleSeries
  | [] => 1
  | x::l => liftLine x * liftDet l

def keep : List Weighted → List ℂˣ
  | [] => []
  | (a,0)::l => a :: keep l
  | (_,_+1)::l => keep l

def scaled (Q : ℂˣ) (l : List Weighted) := l.map (fun x => (Q*x.1,x.2))

theorem constantAt (s : DoubleSeries) (n : ℕ) :
    PowerSeries.coeff n (constant s) =
      PowerSeries.coeff 0 (PowerSeries.coeff n s) :=
  (PowerSeries.coeff_map PowerSeries.constantCoeff n s).trans
    (PowerSeries.coeff_zero_eq_constantCoeff_apply _).symm

theorem atZero (a : ℂˣ) : constant (liftLine (a,0)) = (line a : Series) := by
  simp [constant,liftLine,line]

theorem higher (a : ℂˣ) (n : ℕ) : constant (liftLine (a,n+1)) = 1 := by
  simp [constant,liftLine]

theorem project : ∀ l, constant (liftDet l) = (det (keep l) : Series)
  | [] => (map_one constant).trans Polynomial.coe_one.symm
  | (a,0)::l => by rw [liftDet,map_mul,atZero,project,keep,det,Polynomial.coe_mul]
  | (a,n+1)::l => by rw [liftDet,map_mul,higher,one_mul,project,keep]

theorem scaleKeep (Q : ℂˣ) : ∀ l, keep (scaled Q l) = (keep l).map (Q * ·)
  | [] => rfl
  | (a,0)::l => congrArg (List.cons (Q*a)) (scaleKeep Q l)
  | (_, _+1)::l => scaleKeep Q l

theorem heightZero (Q : ℂˣ) (l : List Weighted) (s : DoubleSeries)
    (e : liftDet l * s = liftDet (scaled Q l)) :
    (det (keep l) : Series) * constant s = (det ((keep l).map (Q * ·)) : Series) :=
  (congrArg (· * constant s) (project l).symm).trans
    ((map_mul constant (liftDet l) s).symm.trans
      ((congrArg constant e).trans
        ((project (scaled Q l)).trans (congrArg (fun k => (det k : Series)) (scaleKeep Q l)))))

theorem zeroEquation (Q : ℂˣ) (l : List Weighted) (s : DoubleSeries)
    (e : liftDet l * s = liftDet (scaled Q l))
    (u : ℕ → ℂ) (h : ∀ n, u n = PowerSeries.coeff 0 (PowerSeries.coeff n s)) :
    ∀ n, factors.multiply (keep l) u n =
      factors.multiply ((keep l).map (Q * ·)) euler.delta n :=
  let eq : gen u = constant s :=
    PowerSeries.ext fun n => (PowerSeries.coeff_mk n u).trans ((h n).trans (constantAt s n).symm)
  (gammaEquation _ _ u).mp
    ((congrArg ((det (keep l) : Series) * ·) eq).trans (heightZero Q l s e))

theorem head : ∀ l, PowerSeries.constantCoeff (liftDet l) = 1
  | [] => map_one _
  | x::l => by simp [liftDet,liftLine,head l]

def ratio (Q : ℂˣ) (l : List Weighted) : DoubleSeries :=
  PowerSeries.invOfUnit (liftDet l) 1 * liftDet (scaled Q l)

theorem equation (Q : ℂˣ) (l : List Weighted) :
    liftDet l * ratio Q l = liftDet (scaled Q l) :=
  (mul_assoc _ _ _).symm.trans ((congrArg (· * liftDet (scaled Q l))
    (PowerSeries.mul_invOfUnit (liftDet l) 1 (head l))).trans (one_mul _))

theorem only (Q : ℂˣ) (l : List Weighted) :
    ∃! f, liftDet l * f = liftDet (scaled Q l) :=
  let hu := PowerSeries.isUnit_iff_constantCoeff.mpr
    (show IsUnit (PowerSeries.constantCoeff (liftDet l)) from (head l).symm ▸ isUnit_one)
  ⟨ratio Q l,equation Q l,fun _ h => hu.mul_left_cancel (h.trans (equation Q l).symm)⟩

def face (Q : ℂˣ) (l : List Weighted) := constant (ratio Q l)

theorem faceRatio (Q : ℂˣ) (l : List Weighted) :
    (det (keep l) : Series) * face Q l = (det ((keep l).map (Q * ·)) : Series) :=
  heightZero Q l _ (equation Q l)

variable {q : ℝ}

theorem faceClears (hq : 1 < q) (l : List Weighted) (b : List (StringBlock ℂˣ))
    (hb : keep l = (scale hq).base b) : Clears (det (Scale.den b)) (face (prime hq) l) :=
  let H := faceRatio (prime hq) l
  ⟨det ((scale hq).num b), gammaClears hq b (face (prime hq) l) (hb ▸ H)⟩

theorem required (hq : 1 < q) (l : List Weighted) (b : List (StringBlock ℂˣ))
    (hb : keep l = (scale hq).base b) (u : ∀ c, c ∈ b → Tempered q c)
    (k : List ℂˣ) (e : Clears (det k) (face (prime hq) l)) :
    ∀ x, count x (Scale.den b) ≤ count x k :=
  let v := face (prime hq) l
  let f := fun n => PowerSeries.coeff n v
  let s : v = gen f := PowerSeries.ext fun n => (PowerSeries.coeff_mk n f).symm
  let H : (det ((scale hq).base b) : Series) * v =
      (det (((scale hq).base b).map (prime hq * ·)) : Series) := hb ▸ faceRatio (prime hq) l
  gammaLower hq b u f (s ▸ H) k (s ▸ e)

theorem detDvd (l k : List ℂˣ) (h : ∀ x, count x l ≤ count x k) :
    det l ∣ det k :=
  let sub : (l : Multiset ℂˣ) ≤ (k : Multiset ℂˣ) :=
    Multiset.coe_le.mpr (List.subperm_iff_count.mpr fun x =>
      (toCount x l) ▸ (toCount x k) ▸ h x)
  let v := Multiset.prod_dvd_prod_of_le (Multiset.map_le_map (f := line) sub)
  by simpa only [detProduct, Multiset.map_coe, Multiset.prod_coe] using v

theorem clearDvd {D p : Poly} {v : Series} (h : Clears D v) (e : D ∣ p) :
    Clears p v :=
  let ⟨u,hu⟩ := h
  let ⟨k,hk⟩ := e
  let w := (congrArg (fun r : Poly => (r : Series)) (hk.trans (mul_comm D k))).trans
    (Polynomial.coe_mul k D)
  ⟨k*u,(congrArg (· * v) w).trans ((mul_assoc _ _ _).trans
    ((congrArg ((k:Series) * ·) hu).trans (Polynomial.coe_mul _ _).symm))⟩

/-- The full ideal of clearing polynomials of the selected series,
including the zero polynomial and polynomials vanishing at t = 0. -/
theorem faceIdeal (hq : 1 < q) (l : List Weighted) (b : List (StringBlock ℂˣ))
    (hb : keep l = (scale hq).base b) (u : ∀ c, c ∈ b → Tempered q c)
    (P : Poly) :
    Clears P (face (prime hq) l) ↔ det (Scale.den b) ∣ P := by
  refine ⟨fun e => ?_,clearDvd (faceClears hq l b hb)⟩
  by_cases hp : P = 0
  · rw [hp]
    exact dvd_zero _
  obtain ⟨k,c,n,hc,z⟩ := splitPoly P hp
  have H := detDvd _ k (required hq l b hb u k (strip hc (z ▸ e)))
  rw [z]
  exact dvd_mul_of_dvd_right H _

end BKN.ComplexShell

#print axioms BKN.ComplexShell.only
#print axioms BKN.ComplexShell.heightZero
#print axioms BKN.ComplexShell.faceIdeal
