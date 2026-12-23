import MST87.EulerBase
import Mathlib.Data.Int.Interval
/-! The ordinary sum and the first moment of the finite q-binomial coefficients. -/
namespace MST87.Jacobi
open PowerSeries Finset MST87.Euler
noncomputable section

private lemma translated {I J : Finset ℤ} (u f : ℤ → PS) (d : ℤ)
    (hu : ∀ z, z ∉ I → u z = 0)
    (hm : ∀ z ∈ I, z+d ∈ J) :
    (∑ z ∈ J, f z * u (z-d)) = ∑ z ∈ I, f (z+d) * u z := by
  refine (sum_of_injOn (fun i : ℤ => i+d) (fun _ _ _ _ h => add_right_cancel h)
    (fun z hz => hm z hz) ?_ ?_).symm
  · intro z _ hz
    exact mul_eq_zero_of_right _ (hu _ (fun h => hz ⟨z-d,h,sub_add_cancel z d⟩))
  · exact fun z _ => by simp only [add_sub_cancel_right]

private lemma advance {I J : Finset ℤ} (u v : ℤ → PS) (d : ℤ) (c : PS)
    (hu : ∀ z, z ∉ I → u z = 0)
    (hv : ∀ z, v z = u z - c * u (z-d))
    (hsub : I ⊆ J) (hm : ∀ z ∈ I, z+d ∈ J) (f : ℤ → PS) :
    (∑ z ∈ J, f z * v z) =
      (∑ z ∈ I, f z * u z) - c * ∑ z ∈ I, f (z+d) * u z := by
  have old : (∑ z ∈ I, f z * u z) = ∑ z ∈ J, f z * u z :=
    sum_subset hsub (fun i _ hi => by rw [hu i hi, mul_zero])
  rw [old, ←translated u f d hu hm, mul_sum, ←sum_sub_distrib]
  exact sum_congr rfl fun z _ => by rw [hv z, mul_sub,mul_left_comm (f z) c]

private lemma total_step {I J : Finset ℤ} (u v : ℤ → PS) (d : ℤ) (c : PS)
    (hu : ∀ z, z ∉ I → u z = 0)
    (hv : ∀ z, v z = u z - c * u (z-d))
    (hsub : I ⊆ J) (hm : ∀ z ∈ I, z+d ∈ J) :
    (∑ z ∈ J, v z) = (1-c) * ∑ z ∈ I, u z := by
  simpa only [one_mul, sub_mul] using advance u v d c hu hv hsub hm (fun _ => 1)

private lemma moment_step {I J : Finset ℤ} (u v : ℤ → PS) (d : ℤ) (c : PS)
    (hu : ∀ z, z ∉ I → u z = 0)
    (hv : ∀ z, v z = u z - c * u (z-d))
    (hsub : I ⊆ J) (hm : ∀ z ∈ I, z+d ∈ J) :
    (∑ z ∈ J, (z:PS)*v z) = (1-c) * (∑ z ∈ I, (z:PS)*u z)
      - c * d * ∑ z ∈ I, u z := by
  rw [advance u v d c hu hv hsub hm (fun z => (z:PS))]
  simp only [Int.cast_add, add_mul, sum_add_distrib, ←mul_sum]
  ring

theorem product (A B n m : ℕ) (ha : 0<A) (hb : B≤A) :
    (∑ z ∈ Finset.Icc (-(m:ℤ)) n, w A B n m z) =
    (∏ i ∈ Finset.range n, (1-(X:PS)^(A*i+B))) *
    (∏ i ∈ Finset.range m, (1-(X:PS)^(A*(i+1)-B))) := by
  induction n with
  | zero =>
    induction m with
    | zero => simp [w_initial]
    | succ m ih =>
      have e := total_step (I := Icc (-(m:ℤ)) 0) (J := Icc (-((m+1:ℕ):ℤ)) 0)
        (w A B 0 m) (w A B 0 (m+1)) (-1) (X^(A*(m+1)-B))
        (by intro z hz; apply w_zero; simp only [mem_Icc] at hz; omega)
        (fun z => by simpa only [sub_neg_eq_add] using w_right A B 0 m z ha hb)
        (by intro z hz; simp only [mem_Icc] at *; omega)
        (by intro z hz; simp only [mem_Icc] at *; omega)
      rw [Nat.cast_zero] at ih ⊢
      rw [e,ih,prod_range_succ]; ring
  | succ n ih =>
    have e := total_step (I := Icc (-(m:ℤ)) n) (J := Icc (-(m:ℤ)) (n+1:ℕ))
      (w A B n m) (w A B (n+1) m) 1 (X^(A*n+B))
      (by intro z hz; apply w_zero; simp only [mem_Icc] at hz; omega)
      (fun z => w_left A B n m z ha hb)
      (by intro z hz; simp only [mem_Icc] at *; omega)
      (by intro z hz; simp only [mem_Icc] at *; omega)
    rw [e,ih,prod_range_succ]; ring

theorem first_moment (n m : ℕ) :
    (∑ z ∈ Icc (-(m:ℤ)) ((n+1:ℕ):ℤ), (z:PS) * w 1 0 (n+1) m z) =
        -(f n 1 * f m 1) := by
  have step (a : ℕ) := moment_step (I := Icc (-(m:ℤ)) a)
    (J := Icc (-(m:ℤ)) (a+1:ℕ)) (w 1 0 a m) (w 1 0 (a+1) m) 1 (X^a)
    (by intro z hz; apply w_zero; simp only [mem_Icc] at hz; omega)
    (fun z => by simpa using w_left 1 0 a m z (by decide) (by decide))
    (by intro z hz; simp only [mem_Icc] at *; omega)
    (by intro z hz; simp only [mem_Icc] at *; omega)
  induction n with
  | zero =>
    rw [step 0, product 1 0 0 m (by decide) (by decide)]
    simp [f]
  | succ n ih =>
    rw [step (n+1), ih, product 1 0 (n+1) m (by decide) (by decide)]
    have no : (∏ i ∈ range (n+1), (1-(X:PS)^(1*i+0))) = 0 :=
      prod_eq_zero (mem_range.mpr (Nat.succ_pos _)) (by simp)
    rw [no, show f (n+1) 1 = f n 1 * (1-X^(n+1)) by simp [f,prod_range_succ]]
    ring

end
end MST87.Jacobi

