import DK.Strict
import DK.Small

/-! Combine interval-product bounds with the lower bound on the ordinary series. -/
noncomputable section
namespace DK
open Finset

private theorem pos_by_eq {f g : R} (hf : Pos f) (e : g = f) : Pos g := e.symm ▸ hf

private theorem plus_split {n : ℕ} (hn : 3 ≤ n) :
    plus n n = (1+q^(2*n-1))*(1+q^n)*plus (n+1) (n-2) := by
  rw [show plus n n = plus n (n-2+1+1) by rw [show n-2+1+1=n by omega], plus,
      prod_range_succ, prod_range_succ']
  rw [show n+(n-2+1)=2*n-1 by omega, Nat.add_zero, plus,
      show (fun k : ℕ => 1 + q^(n+(k+1))) = fun k => 1 + q^(n+1+k) from
        funext (fun k => by rw [show n+(k+1)=n+1+k by omega])]
  ac_rfl

private theorem nonconstant (a l : ℕ) : Pos (plus a l - 1) :=
  Nat.rec (motive := fun t => Pos (plus a t - 1)) (by simp [plus, pos_zero])
    (fun t ih => pos_by_eq (ih.add ((pos_plus a t).mul (pos_pow (a+t))))
      (by rw [show plus a (t+1) = plus a t * (1+q^(a+t)) from prod_range_succ _ _]
          ring)) l

/-- For even `n`, set `a = q^n`, `b = q^(2*n-1)`, `c = q^(3*n)` and `e = q^(2*n+2)`.
The five positive summands use `e*((1+b)*(1+a)*r-b)`, the terms left over from
`q^(5*n)` and `q^(3*n+2)`, the left shift, `c*b*r`, and the right shift. -/
private theorem even_balance {a b c e r : R}
    (ha : Pos a) (hb : Pos b) (hc : Pos c) (he : Pos e) (hr : Pos r) (hr' : Pos (r-1))
    (hleft : Pos (q*(1+a)*r - (r-1))) (hright : Pos ((1+b)*r - q*(r-1)))
    (heb : e*b = c*q*a) :
    Pos ((e + c - c*q + c*q*q + c*q*b)*((1+b)*(1+a)*r) - c*r + c*q) := by
  have h₁ := he.mul (((pos_one.add ha).mul hr).add (hb.mul (hr'.add (ha.mul hr))))
  have h₂ := (((hc.mul pos_q).mul (hb.add pos_q)).mul hb).mul ((pos_one.add ha).mul hr)
  have h₃ := (hc.mul pos_q).mul hleft
  have h₄ := (hc.mul hb).mul hr
  have h₅ := (hc.mul ha).mul hright
  exact pos_by_eq ((((h₁.add h₂).add h₃).add h₄).add h₅) (by linear_combination heb)

/-- The extra monomial from `strict_bound` has exponent `3*n+1` for even `n`
and `3*n` for odd `n`. It pays for the constant term in the shifted product. -/
private theorem correction {n : ℕ} (hn : 3 ≤ n) :
    Pos (low n * plus n n - q^(3*n)*plus (n+1) (n-2) + q^(2*((3*n+2)/2)-1)) := by
  rw [plus_split hn, low]
  have hs : Pos ((1+q^(2*n-1))*plus (n+1) (n-2) - q*(plus (n+1) (n-2)-1)) := by
    simpa only [show n+1+(n-2) = 2*n-1 by omega] using shift_right (n+1) (n-2)
  split
  · rw [show 2*((3*n+2)/2)-1 = 3*n+1 by omega,
        show q^(5*n) = q^(3*n+1)*q^(2*n-1) by rw [← pow_add, show 3*n+1+(2*n-1) = 5*n by omega],
        pow_succ q (3*n+1), pow_succ q (3*n)]
    exact even_balance (pos_pow n) (pos_pow (2*n-1)) (pos_pow (3*n)) (pos_pow (2*n+2))
      (pos_plus (n+1) (n-2)) (nonconstant (n+1) (n-2)) (shift_left n (n-2)) hs
      (by rw [← pow_succ, ← pow_add, ← pow_add, show 2*n+2+(2*n-1) = 3*n+1+n by omega])
  · rw [show 2*((3*n+2)/2)-1 = 3*n by omega,
        show q^(3*n) = q^(3*n-1)*q by rw [← pow_succ, show 3*n-1+1 = 3*n by omega]]
    exact pos_by_eq ((pos_pow (3*n-1)).mul (hs.add
      (((pos_one.add (pos_pow (2*n-1))).mul (pos_pow n)).mul (pos_plus (n+1) (n-2))))) (by ring)

/-- Pass from the lower bound on ordinary partitions to the overpartition inequality. -/
theorem assemble {n : ℕ} (hn : 3 ≤ n) (h : Pos (H n - (1 + q^n + low n))) :
    Pos (target n) := by
  refine pos_by_eq (((h.mul (pos_plus n n)).add
    (strict_bound (j := (3*n+2)/2) hn (by omega) (by omega))).add (correction hn)) ?_
  unfold target H
  ring

/-- The first two series reduce to `1+2*q` and `1+2*q^2/(1-q^3)`. -/
theorem small_n {n : ℕ} (hn : 0 < n) (hn' : n < 3) : Pos (target n) := by
  rcases (show n = 1 ∨ n = 2 by omega) with rfl | rfl
  · refine pos_by_eq ((pos_one.add pos_q).add pos_q) ?_
    simp [target, plus, recip]
    linear_combination (1+q) * geom_cancel (by decide : 0 < 1)
  · refine pos_by_eq (pos_one.add (((pos_pow 2).add (pos_pow 2)).mul
      (pos_geom (by decide : 0 < 3)))) ?_
    simp [target, plus, recip, prod_range_succ]
    linear_combination
      ((1-q)*(1-q^3)+2*q^2)*geom 3 * geom_cancel (by decide : 0 < 2) +
      (1-q) * geom_cancel (by decide : 0 < 3)

end DK
end
