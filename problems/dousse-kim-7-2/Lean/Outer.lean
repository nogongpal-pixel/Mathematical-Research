import TailIntegrated
import BoxNorm
import Geometric
import Factorization

open QProof.Tail Real Finset
namespace DK72
noncomputable section

theorem at_origin (m n d : ℕ) :
    projection (box m n) d 0 = (boxEval m n 1).re := by
  simp [projection, boxEval]

theorem at_zero (m n d : ℕ) (hn : 0 < n) : 0 < projection (box m n) d 0 :=
  (show 0 < (2*(n:ℝ))^m / m.factorial by have := Nat.factorial_pos m; positivity).trans_le
    ((boxEval_lower m n).trans_eq (at_origin m n d).symm)

theorem outer (m n d : ℕ) (hn : 100 ≤ n) :
    (n:ℝ)^3 * |∫ θ in ((l₂ m:ℝ)/2)/(n:ℝ)..π, 4*sin (θ/2)^2 * projection (box m n) d θ|
      ≤ projection (box m n) d 0 * (V m n : ℝ) := by
  refine tail_integrated m n d hn (phi_cont n) (phi_estimate n (by omega)) (fun θ => ?_)
  have hn' : 0<n := by omega
  have hproj : |projection (box m n) d θ| ≤ ‖boxEval m n (Complex.exp (θ*Complex.I))‖ := by
    unfold projection
    refine (Complex.abs_re_le_norm _).trans_eq ?_
    simp [boxEval, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  refine (hproj.trans (boxEval_exp_norm m n hn' θ)).trans ?_
  rw [Major.factorization m n hn', at_origin]
  exact mul_le_mul_of_nonneg_right (boxEval_lower m n)
    (sum_nonneg fun i _ => by unfold phi; positivity)

end
end DK72

