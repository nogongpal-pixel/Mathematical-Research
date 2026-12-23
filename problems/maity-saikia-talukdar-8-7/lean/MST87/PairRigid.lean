import MST87.Duplication
namespace MST87
noncomputable section
open PowerSeries Finset
abbrev sq4 := stretch 4 (by decide)
abbrev sq8 := stretch 8 (by decide)

lemma low_mul {u a : PS} {n : ℕ} (h : ∀ k < n, coeff k u = 0) :
    coeff n (u*a) = coeff n u * constantCoeff a := by
  rw [coeff_mul,sum_eq_single (n,0)]
  · simp
  · intro p hp hne
    rw [mem_antidiagonal] at hp
    simp [h p.1 (lt_of_le_of_ne (by omega) (fun e => hne (Prod.ext e (by omega))))]
  · simp

lemma low_zero {u a : PS} {n : ℕ} (h : ∀ k ≤ n, coeff k u = 0) :
    coeff n (u*a) = 0 := by
  rw [low_mul (fun k hk => h k hk.le),h _ le_rfl,zero_mul]

theorem pair_rigid (a b c d : PS) (ca : constantCoeff a = constantCoeff b)
    (cc : constantCoeff c = 1) (cd : constantCoeff d = 1)
    (ac : a = sq4 (negq a) - 2 * X * sq8 c)
    (bd : b = sq4 (negq b) - 2 * X * sq8 d)
    (cx : c^2 = negq a * dbl c) (dy : d^2 = negq b * dbl d) :
    a=b ∧ c=d := by
  have h : ∀ n, coeff n (a-b) = 0 ∧ coeff n (c-d) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => simp [ca,cc,cd]
      | succ n =>
        have ht : coeff (n+1) (a-b) = 0 := by
          have e : a-b = sq4 (negq (a-b)) - 2 * (X * sq8 (c-d)) := by
            simp only [map_sub]
            linear_combination ac - bd
          rw [e,map_sub,cn2,coeff_succ_X_mul]
          simp only [ite_self,mul_zero,sub_zero,sq4,sq8,coeff_stretch,negq,coeff_rescale,(ih ((n+1)/4) (by omega)).1,
            (ih (n/8) (by omega)).2]
        refine ⟨ht,?_⟩
        have hc : ∀ k ≤ n+1, coeff k (negq (a-b)) = 0 := by
          intro k hk
          have f := (lt_or_eq_of_le hk).elim (fun h => (ih k h).1)
            (fun e => show coeff k (a-b) = 0 from e.symm ▸ ht)
          rw [negq,coeff_rescale,f,mul_zero]
        have hd : ∀ k ≤ n+1, coeff k (dbl (c-d)) = 0 := by
          intro k hk
          simp only [ite_self,dbl,coeff_stretch,(ih (k/2) (by omega)).2]
        have g : (c-d)*(c+d) = negq (a-b) * dbl c + dbl (c-d) * negq b := by
          simp only [map_sub]
          linear_combination cx - dy
        have hg := congrArg (coeff (n+1)) g
        rw [low_mul (fun k hk => (ih k hk).2),map_add (coeff (n+1)),low_zero hc,low_zero hd,
          map_add,cc,cd] at hg
        omega
  exact ⟨sub_eq_zero.mp (by ext n; rw [(h n).1,map_zero]),
    sub_eq_zero.mp (by ext n; rw [(h n).2,map_zero])⟩

end
end MST87
