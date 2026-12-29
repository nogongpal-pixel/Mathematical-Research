import GridCuts

namespace QueensGrid
open QueensGrowth QueensGeometry QueensUpper

theorem singleton : Admissible 1 1 [((0,0),1)] := by
  have h : AxisN 1 0 := ⟨1,by decide,by decide,by decide⟩
  have cover : ∀ i, AxisN 1 i → i=0 := by
    rintro i ⟨j,l,u,r⟩
    omega
  constructor
  · simp
  · intro p hp; obtain rfl := List.mem_singleton.mp hp; exact ⟨h,h⟩
  · intro i hi; rw [cover i hi]; rfl
  · intro i hi; rw [cover i hi]; rfl
  · intro d; simp [load, QueensChain.total]; split <;> omega
  · intro d; simp [load, QueensChain.total]; split <;> omega

theorem below_pos : Below 1 66 := by
  refine ⟨by decide,by decide,1,65,by decide,by decide,by decide,?_⟩
  intro h
  have a := h 1 (by decide) 1 (by decide) _ singleton 0 (by decide) (by decide) 1 (by decide)
  exact (by decide : ¬ (massPower 1 0 1 * ((1^(1+1))^(3*1) * 65^1)^1 ≤
    gridMoment 0 1 [((0,0),1)] * (((1+1)^(1+1))^(3*1) * (1*1)^1)^1)) a

/-- An ordinary-grid bound follows from the ordinary root tests alone
when instantiated at the grid cut. -/
theorem grid_of_ordinary (ord : OrdinaryRoots Below Above) : OrdinaryGridLower := by
  intro p hp
  have h2 : 0 < 2*p := by omega
  obtain ⟨a,b,u,v,lo,hi,near⟩ := close_tests rounded ⟨1,66,below_pos⟩ located ord _ h2
  obtain ⟨N,hn⟩ := ord.1 a b lo
  obtain ⟨r,hr,M,hm⟩ := stirling _ h2
  refine ⟨N+M+1, ?_⟩
  intro n large D hD X ok t le ge
  have est := ceiling n (by omega) D hD X ok t le ge _ _ hi r hr
  exact two_errors (Nat.pow_pos (Nat.pow_pos hr)) (Nat.pow_pos hi.2.1) est
    (hm n (by omega)) (price lo.2.1 near (hn n (by omega)))

theorem profile_of_ordinary {c : Int} (hc : c = 0 ∨ c = 1)
    (ord : OrdinaryRoots Below Above) : ProfileInput c :=
  profile_of_grid hc (grid_of_ordinary ord)

def roundUp (x y n : Nat) := x*n / y + 1

theorem up_ge {x y n : Nat} (hy : 0 < y) : x*n ≤ y * roundUp x y n := by
  have h := Nat.mod_add_div (x*n) y
  have lt := Nat.mod_lt (x*n) hy
  rw [roundUp,Nat.mul_succ]
  omega

theorem up_le {x y n a b : Nat} (hy : 0 < y) (gap : x*b < a*y)
    (hk : b*y ≤ n) : b * roundUp x y n ≤ a*n := by
  apply Nat.le_of_mul_le_mul_right _ hy
  have h : roundUp x y n * y ≤ x*n + y := by
    rw [roundUp,Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  calc
    _ = b * (roundUp x y n * y) := Nat.mul_assoc _ _ _
    _ ≤ b * (x*n+y) := Nat.mul_le_mul_left _ h
    _ = x*b*n + b*y := by rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm b x]
    _ ≤ x*b*n + n := Nat.add_le_add_left hk _
    _ = (x*b+1)*n := (Nat.succ_mul _ _).symm
    _ ≤ a*y*n := Nat.mul_le_mul_right _ gap
    _ = _ := Nat.mul_right_comm _ _ _

theorem up_grid {x y : Nat} (hy : 0 < y) (hc : Covers x y) {p : Nat} (hp : 0 < p) :
    Eventually fun n => ∀ D, 0 < D → ∀ X, Admissible n D X → ∀ t, n-1 ≤ t → t ≤ n →
    (massPower n t D * (adjNum n)^D)^p ≤
      (2^n)^D * (gridMoment t D X * (adjDen n)^D * (roundUp x y n ^ n)^D)^p := by
  obtain ⟨r,hr,M,hm⟩ := stirling (2*p) (by omega)
  refine ⟨M+1, ?_⟩
  intro n large D hD X ok t le ge
  have h := hc n (by omega) D hD X ok t le ge r hr
  have test : (x*n)^n ≤ y^n * roundUp x y n ^ n := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left (up_ge hy) _
  exact two_errors (Nat.pow_pos (Nat.pow_pos hr)) (Nat.pow_pos hy) h
    (hm n (by omega)) (Nat.le_trans (Nat.pow_le_pow_left test _)
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))))

#print axioms profile_of_ordinary
end QueensGrid
