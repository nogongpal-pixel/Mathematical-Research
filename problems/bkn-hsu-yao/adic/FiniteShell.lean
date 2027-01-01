/-
Model ID: GPT-6 (exact ID unavailable)
Reduction from the actual integral array to a finite sum at every degree.
-/
import Expansion

noncomputable section
namespace BKN.Five

lemma outsideRect (a : ℂ) (d k l : ℕ) (h : 2*d < k ∨ 4*d < l) :
    coeff a d k l = 0 :=
  let eq := outside d ((d:ℤ)-k) (((2*d:ℕ):ℤ)-l) (by omega)
  by simp only [coeff, eq, Complex.ofReal_zero, mul_zero]

def row (a w : ℂ) (d k : ℕ) : ℂ :=
  ∑ l ∈ Finset.range (4*d+1), coeff a d k l * w^l

def shell (a v w : ℂ) (d : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (2*d+1), row a w d k * v^k

lemma rowSum (a w : ℂ) (d k : ℕ) :
    PowSum (coeff a d k) w (row a w d k) :=
  hasSum_sum_of_ne_finset_zero (s := Finset.range (4*d+1)) fun l hl =>
    let ne := mt Finset.mem_range.mpr hl
    (congrArg (· * w^l) (outsideRect a d k l (.inr (by omega)))).trans (zero_mul _)

lemma shellSum (a v w : ℂ) (d : ℕ) :
    GridSum (coeff a d) v w (shell a v w d) :=
  let vanish (k : ℕ) (hk : k ∉ Finset.range (2*d+1)) : row a w d k * v^k = 0 :=
    let ne := mt Finset.mem_range.mpr hk
    let eq : row a w d k = 0 :=
      Finset.sum_eq_zero fun l _ =>
        (congrArg (· * w^l) (outsideRect a d k l (.inl (by omega)))).trans (zero_mul _)
    (congrArg (· * v^k) eq).trans (zero_mul _)
  ⟨row a w d, rowSum a w d, hasSum_sum_of_ne_finset_zero vanish⟩

theorem expand {a u v w s : ℂ} (h : HasSum (fun d => shell a v w d * u^d) s) :
    Expansion (coeff a) u v w s :=
  ⟨_, shellSum a v w, h⟩

end BKN.Five
