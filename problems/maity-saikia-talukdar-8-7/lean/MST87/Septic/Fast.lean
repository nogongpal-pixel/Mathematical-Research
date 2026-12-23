import MST87.Septic.Eval
namespace MST87.Septic.Eqn

/-- Direct recursor for kernel reduction. -/
noncomputable def simple (k x : ℕ) : Eqn → ℕ :=
  Eqn.rec (motive := fun _ => ℕ) id k x (fun _ _ a b => a+b) (fun _ _ a b => a*b)
    (fun _ n a => a^n)

theorem simple_eq (p : Eqn) (k x : ℕ) : simple k x p = p.run k x := by
  induction p <;> simp_all [simple,run]

noncomputable def quick (p : Eqn) (w l d : ℕ) : Bool :=
  let b := 2^w
  let m := b^l
  let high := b^d
  let v := simple b m p
  let mask := (3*high-3)/(b-1)
  decide (simple 1 1 p < b) && decide (simple b 1 p < m) &&
    decide (v < high) && ((v &&& mask) == 0)

theorem quick_eq (p : Eqn) (w l d : ℕ) :
    p.quick w l d = p.verify w l d := by simp only [quick,verify,simple_eq]
end MST87.Septic.Eqn
