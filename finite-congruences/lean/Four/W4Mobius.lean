import Four.W4Z
import Four.W4Transform

/-! # Composition of the four transformed primitives -/
noncomputable section
namespace Four.WeightFour
open Finset
variable {K : Type*} [Field K] {p : ℕ}

namespace Agree
variable {f g : ℕ → K}

theorem pt_eq (h : Agree p f g) (z : K) : pt p f z = pt p g z :=
  sum_congr rfl fun n hn => congrArg (· * z^n) (h n (mem_range.mp hn))

theorem on_op (h : Agree p f g) (a : K) : Agree p (op a f) (op a g) :=
  fun n hn => congrArg (fun u => (a^n)⁻¹ * u / (n:K))
    (Agree.pt_eq (p := n) (f := f) (g := g) (fun j hj => h j (hj.trans hn)) a)

theorem on_kk (h : Agree p f g) : Agree p (kk f) (kk g) :=
  fun n hn => congrArg (· / (n:K)) (h n hn)

theorem on_jj (h : Agree p f g) : Agree p (jj f) (jj g) :=
  fun n hn => congrArg₂ (· - ·) (h.on_op 1 n hn) (h.on_op (-1) n hn)

end Agree

variable [Fact p.Prime] [CharP K p]

/-- Compose the three changes of the outer primitives and restore the degree-p term. -/
theorem mobius (hp : 5 < p) (c z : K) (φ : ℕ → K) (hz : 1+z ≠ 0)
    (hc : Agree p (tr p (op c seed)) (pt p (op c seed) 1 • seed + φ)) :
    let P := op c seed
    let F := op 1 P
    let G := jj F
    let Y := kk G
    (1+z)^p * pt p Y ((1-z)/(1+z)) =
      pt p Y 1 + z^p * pt p Y (-1) - pt p G 1 * pt p (jj seed) z -
      (pt p F 1 + pt p F (-1)) * pt p (jj (op 1 seed)) z +
      pt p P 1 * pt p (jj (kk (jj seed))) z -
      pt p (jj (kk (kk φ + op (-1) φ))) z := by
  intro P F G Y
  have hP : Agree p (tr p P - pt p P 1 • seed) φ := fun n hn => by
    rw [Pi.sub_apply, hc n hn, Pi.add_apply, add_sub_cancel_left]
  have hF : Agree p (tr p F - pt p F 1 • seed)
      (pt p P 1 • jj seed - (kk φ + op (-1) φ)) := fun n hn => by
    rw [Pi.sub_apply, tr_l hp P n hn, Pi.add_apply, Pi.sub_apply, Pi.add_apply,
      hP.on_kk n hn, hP.on_op (-1) n hn, Pi.sub_apply, Pi.add_apply]
    ring
  have hG : Agree p (tr p G)
      (pt p G 1 • seed - kk (pt p P 1 • jj seed - (kk φ + op (-1) φ)) +
       (pt p F 1 + pt p F (-1)) • op 1 seed) := fun n hn => by
    rw [tr_j hp F n hn, Pi.add_apply, Pi.sub_apply, hF.on_kk n hn, Pi.add_apply, Pi.sub_apply]
  have hY := tr_k hp G (by simp [G, jj, op])
  rw [star_eval hp Y z hz, hY.pt_eq z, pt_sub, pt_smul, pt_seed hp, hG.on_jj.pt_eq]
  simp only [jj_add, jj_sub, jj_smul, kk_sub, kk_smul, pt_add, pt_sub, pt_smul]
  ring

end Four.WeightFour
end
