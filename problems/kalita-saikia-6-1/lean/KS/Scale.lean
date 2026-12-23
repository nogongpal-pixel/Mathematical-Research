import KS.Count
import KS.MixDiv
namespace KS
open Finset
noncomputable section

theorem scaled2 (n : ℕ) : cf (4*n) (S^2) = cf n (S^2) := by
  have count := countS.mul countS
  obtain ⟨s,hs,cs⟩ := count n
  obtain ⟨t,ht,ct⟩ := count (4*n)
  simp only at hs ht
  rw [pow_two, cs, ct]
  congr 1
  have par (x : ℕ × ℕ) (hx : x ∈ t) : x.1%2=0 ∧ x.2%2=0 := by
    rw [ht] at hx
    have f (j : ℕ) : j^2%4=j%2 := by
      rw [pow_two,Nat.mul_mod]
      have q := Nat.mod_lt j (by decide : 0<4)
      interval_cases e : j%4 <;> omega
    have e := f x.1
    have d := f x.2
    omega
  refine card_nbij' (fun x => (x.1/2,x.2/2)) (fun x => (2*x.1,2*x.2)) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨h1,h2⟩ := par x hx
    have H := (ht x).1 hx
    rw [mem_coe,hs]
    dsimp
    refine ⟨⟨by omega,by omega⟩,?_⟩
    have z := H.2
    rw [show x.1 = 2*(x.1/2) by omega, show x.2 = 2*(x.2/2) by omega, mul_pow, mul_pow] at z
    omega
  · intro x hx
    have H := (hs x).1 hx
    rw [mem_coe,ht]
    dsimp
    rw [mul_pow,mul_pow]
    omega
  · intro x hx
    obtain ⟨h1,h2⟩ := par x hx
    ext <;> dsimp <;> omega
  · intro x _
    simp

theorem scaled3 (n : ℕ) : cf (4*n) (S^3) = cf n (S^3) := by
  have count := countS.mul (countS.mul countS)
  obtain ⟨s,hs,cs⟩ := count n
  obtain ⟨t,ht,ct⟩ := count (4*n)
  simp only at hs ht
  rw [show S^3 = S*(S*S) by ring, cs, ct]
  congr 1
  have par (x : ℕ × ℕ × ℕ) (hx : x ∈ t) : x.1%2=0 ∧ x.2.1%2=0 ∧ x.2.2%2=0 := by
    rw [ht] at hx
    have f (j : ℕ) : j^2%4=j%2 := by
      rw [pow_two,Nat.mul_mod]
      have q := Nat.mod_lt j (by decide : 0<4)
      interval_cases e : j%4 <;> omega
    have e := f x.1
    have d := f x.2.1
    have d' := f x.2.2
    omega
  refine card_nbij' (fun x => (x.1/2,x.2.1/2,x.2.2/2)) (fun x => (2*x.1,2*x.2.1,2*x.2.2)) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨h1,h2,h3⟩ := par x hx
    have H := (ht x).1 hx
    rw [mem_coe,hs]
    dsimp
    refine ⟨⟨by omega,by omega,by omega⟩,?_⟩
    have z := H.2
    rw [show x.1 = 2*(x.1/2) by omega, show x.2.1 = 2*(x.2.1/2) by omega,
        show x.2.2 = 2*(x.2.2/2) by omega, mul_pow, mul_pow, mul_pow] at z
    omega
  · intro x hx
    have H := (hs x).1 hx
    rw [mem_coe,ht]
    dsimp
    rw [mul_pow,mul_pow,mul_pow]
    omega
  · intro x hx
    obtain ⟨h1,h2,h3⟩ := par x hx
    ext <;> dsimp <;> omega
  · intro x _
    simp

lemma nsq (n : ℕ) (h : Good n) : sq n = 0 := by
  unfold Good at h
  have ho := mix_sq_mod8 n.sqrt
  simp [sq,show n.sqrt^2 ≠ n by omega]

lemma par_cf (G : Series) (n : ℕ)
    (h : ∀ j, j+j=n → 2 ∣ cf j G) : 2 ∣ cf n (G^2) := by
  let f := fun i j : ℕ => if i+j=n then cf i G * cf j G else 0
  have d := sum_diag (range (n+1)) f (by intro i j; simp [f, add_comm i j,mul_comm])
  have e : cf n (G^2) = ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), f i j := by
    rw [pow_two,cf,PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => cf i G * cf j G)]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [sum_eq_single (n-i)]
    · simp [f,show i+(n-i)=n by omega,cf]
    · intro j _ hj
      simp [f,show i+j ≠ n by omega]
    · intro hj
      exact False.elim (hj (mem_range.mpr (by omega)))
  have q : 2 ∣ ∑ i ∈ range (n+1), f i i := by
    apply dvd_sum
    intro i _
    unfold f
    split
    · exact dvd_mul_of_dvd_left (h i (by assumption)) _
    · exact dvd_zero _
  omega
end
end KS
