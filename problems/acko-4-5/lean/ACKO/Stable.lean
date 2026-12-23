import ACKO.Step

/-! Coefficient stabilisation and the two recurrences as power series. -/
namespace ACKO
open KS KS.Jacobi PowerSeries Finset
noncomputable section

def YY (h : ℕ) : Series := mk fun n => cf n (Y h (n+1))
def DD (h : ℕ) : Series := mk fun n => cf n (D h (n+1))

namespace Stab
variable {n : ℕ} {f g u v : Series}
lemma add (a : Agree n f g) (b : Agree n u v) : Agree n (f+u) (g+v) := by
  intro i hi
  simp only [cf, map_add, a i hi, b i hi]

lemma sub (a : Agree n f g) (b : Agree n u v) : Agree n (f-u) (g-v) := by
  intro i hi
  simp only [cf, map_sub, a i hi, b i hi]

lemma lift (a : Agree n f g) (c : Series) : Agree n (c*f) (c*g) :=
  (Agree.refl c).mul a

lemma cut {s : ℕ} (h : n < s) : Agree n (q^s) 0 := by
  intro i hi
  simp [cf, q, coeff_X_pow, show i ≠ s by omega]

lemma uZero (h s : ℕ) (hs : n < s) : Agree n (U h s) 0 := by
  have a := cut (n := n) (s := 3*s) (by omega)
  simpa only [U, zero_mul] using (((a.mul (Agree.refl (plusProd (h+2*s-1)))).mul
    (Agree.refl (evenInv (h+s)))).mul (Agree.refl (evenInv s)))

lemma stable (w : ℕ → Series) (hw : ∀ i s, i < s → Agree i (w s) 0)
    (N : ℕ) (hN : n < N) :
    Agree n (mk (fun i => cf i (∑ s ∈ range (i+1), w s))) (∑ s ∈ range N, w s) := by
  intro i hi
  have hiN : i+1 ≤ N := by omega
  rw [cf, coeff_mk]
  simp only [cf, map_sum]
  refine sum_subset (range_mono hiN) ?_
  intro s _ hs
  have e := hw i s (by simp only [mem_range] at hs; omega) i le_rfl
  simpa only [cf, map_zero] using e

lemma y (h N : ℕ) (hN : n < N) : Agree n (YY h) (Y h N) :=
  stable (U h) (fun _ s hs => uZero h s hs) N hN

lemma d (h N : ℕ) (hN : n < N) : Agree n (DD h) (D h N) := by
  refine stable (term h) ?_ N hN
  intro i s hs
  simpa only [term, mul_zero] using lift (uZero h s hs)
    (q^h * (1-q^h) * (1+q^(h+2*s)) * geo (h+2*s))

lemma ident (l : Agree n f g) (r : Agree n u v) (e : g = v) : cf n f = cf n u :=
  (l n le_rfl).trans ((congrArg (cf n) e).trans (r n le_rfl).symm)

end Stab

theorem yStep (h : ℕ) (hh : 0 < h) :
    (1+q^h)*YY h - (1-q^2*(q^h)^2)*YY (h+1) =
      q^(h+3)*(1+q^(h+2))*YY (h+2) := by
  ext n
  exact Stab.ident (Stab.sub (Stab.lift (Stab.y h (n+2) (by omega)) _)
    (Stab.lift (Stab.y (h+1) (n+2) (by omega)) _))
    (Stab.lift (Stab.y (h+2) (n+1) (by omega)) _) (Step.ySum h (n+1) hh)

theorem dStep (h : ℕ) (hh : 0 < h) :
    DD h + q^(h+1)*DD (h+2) = q^h*(1-(q^(h+1))^2)*YY (h+1) := by
  ext n
  exact Stab.ident (Stab.add (Stab.d h (n+2) (by omega))
    (Stab.lift (Stab.d (h+2) (n+1) (by omega)) _))
    (Stab.lift (Stab.y (h+1) (n+2) (by omega)) _) (Step.dSum h (n+1) hh)

def Z (h : ℕ) : Series :=
  (1+q^h)*(1+q^(h+1))*(YY h + q^(h+2)*YY (h+1))

lemma Z_const (h : ℕ) (hh : 0 < h) : Z h = Z (h+1) := by
  have eq := yStep h hh
  unfold Z
  simp only [show h+1+1 = h+2 by omega, show h+1+2 = h+3 by omega,
    pow_add q h 1, pow_add q h 2, pow_add q h 3, pow_one] at eq ⊢
  linear_combination (1 + q^h * q) * eq

lemma Z_iter (h r : ℕ) (hh : 0 < h) : Z h = Z (h+r) := by
  induction r with
  | zero => rfl
  | succ r ih => exact ih.trans (Z_const (h+r) (by omega))

end
end ACKO
