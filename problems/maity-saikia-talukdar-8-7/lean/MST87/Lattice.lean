import MST87.Base
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith

namespace MST87
open PowerSeries Finset
noncomputable section
open scoped Classical
namespace Lattice

/- Truncate both coordinates symmetrically. The extra 1 accommodates x = -1
for the triangular series, which also contributes in degree zero. -/
def I (n : ℕ) : Finset ℤ := Icc (-((n:ℤ)+1)) ((n:ℤ)+1)
def A (d : ℕ) (x : ℤ) := d * x.natAbs^2
def B (d : ℕ) (x : ℤ) := d * (x*(x+1)).toNat
def C (x : ℤ) := if x%2=0 then (1:ℤ) else -1


def S (d n : ℕ) := (I n ×ˢ I n).filter fun p =>
  A d p.1 + A (3*d) p.2 = n ∧ (p.1-p.2)%2=1
def T (d n : ℕ) := (I n ×ˢ I n).filter fun p =>
  d + B d p.1 + B (3*d) p.2 = n
def EvenDiff (p : ℤ × ℤ) := (p.1-p.2)%2=0
def U (p : ℤ × ℤ) := ((p.1+3*p.2-1)/2,(p.1-p.2-1)/2)
def V (p : ℤ × ℤ) := ((p.1+3*p.2+2)/2,(p.1-p.2)/2)
def swap (p : ℤ × ℤ) := (-1-p.1,p.2)

lemma norm (d : ℕ) (x y u v : ℤ) (hu : 2*u=x+3*y-1) (hv : 2*v=x-y-1) :
    (d:ℤ)*x^2 + 3*d*y^2 = d + d*(u*(u+1)) + 3*d*(v*(v+1)) := by
  apply mul_left_cancel₀ (show (4:ℤ) ≠ 0 by decide)
  linear_combination -(d:ℤ) * (2*u+x+3*y+1) * hu -
    3*(d:ℤ)*(2*v+x-y+1)*hv

lemma intA (d : ℕ) (x : ℤ) : (A d x : ℤ) = d*x^2 := by
  simp [A, sq_abs]

lemma intB (d : ℕ) (x : ℤ) : (B d x : ℤ) = d*(x*(x+1)) := by
  simp [B, Int.toNat_of_nonneg (show 0 ≤ x*(x+1) by
    rcases show x ≤ -1 ∨ 0 ≤ x by omega with h|h <;> nlinarith)]

lemma sq_le (x : ℤ) : x ≤ x^2 ∧ -x ≤ x^2 := by
  rcases show x ≤ -1 ∨ x = 0 ∨ 1 ≤ x by omega with h|h|h <;> constructor <;> nlinarith

lemma tri_le (x : ℤ) : x ≤ x*(x+1) ∧ -x-1 ≤ x*(x+1) := by
  constructor <;> nlinarith [sq_nonneg (x+1)]

lemma bounded {d n : ℕ} (hd : 0 < d) (x : ℤ) (h : A d x ≤ n ∨ B d x ≤ n) : x ∈ I n := by
  have h1 : A 1 x ≤ A d x := Nat.mul_le_mul_right _ hd
  have h2 : B 1 x ≤ B d x := Nat.mul_le_mul_right _ hd
  have e := intA 1 x
  have f := intB 1 x
  have g := sq_le x
  have i := tri_le x
  simp only [I, mem_Icc, Nat.cast_one, one_mul] at e f ⊢
  omega

variable {d n : ℕ}

lemma memS (hd : 0 < d) (p : ℤ × ℤ) :
    p ∈ S d n ↔ A d p.1 + A (3*d) p.2 = n ∧ (p.1-p.2)%2=1 :=
  ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_product.mpr
    ⟨bounded hd _ (.inl (by omega)), bounded (show 0 < 3*d by omega) _ (.inl (by omega))⟩, h⟩⟩

lemma memT (hd : 0 < d) (p : ℤ × ℤ) :
    p ∈ T d n ↔ d + B d p.1 + B (3*d) p.2 = n :=
  ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_product.mpr
    ⟨bounded hd _ (.inr (by omega)), bounded (show 0 < 3*d by omega) _ (.inr (by omega))⟩, h⟩⟩

lemma eqdeg (d : ℕ) (x y u v : ℤ) (hu : 2*u=x+3*y-1) (hv : 2*v=x-y-1) :
    A d x + A (3*d) y = d + B d u + B (3*d) v := by
  apply Int.ofNat_inj.mp
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, intA, intB] using norm d x y u v hu hv

lemma U_map (hd : 0 < d) (p : ℤ × ℤ) (h : p ∈ S d n) :
    U p ∈ (T d n).filter EvenDiff := by
  have h1 := (memS hd _).mp h
  refine mem_filter.mpr ⟨(memT hd _).mpr ((eqdeg d p.1 p.2 (U p).1 (U p).2
    (by simp only [U]; omega) (by simp only [U]; omega)).symm.trans h1.1), ?_⟩
  simp only [EvenDiff, U]
  omega

lemma V_map (hd : 0 < d) (p : ℤ × ℤ) (h : p ∈ (T d n).filter EvenDiff) :
    V p ∈ S d n := by
  have h1 := (memT hd _).mp (mem_filter.mp h).1
  have h2 : (p.1-p.2)%2=0 := (mem_filter.mp h).2
  refine (memS hd _).mpr ⟨(eqdeg d (V p).1 (V p).2 p.1 p.2
    (by simp only [V]; omega) (by simp only [V]; omega)).trans h1, ?_⟩
  change ((p.1+3*p.2+2)/2-(p.1-p.2)/2)%2=1
  omega

lemma cardS (hd : 0 < d) :
    #(S d n) = #((T d n).filter EvenDiff) :=
  card_nbij' U V (U_map hd) (V_map hd)
    (fun p hp => by
      have h := ((memS hd _).mp hp).2
      simp only [U, V, Prod.ext_iff]
      omega)
    (fun p hp => by
      have h : (p.1-p.2)%2=0 := (mem_filter.mp hp).2
      simp only [U,V,Prod.ext_iff]
      omega)

lemma swap_mem (hd : 0 < d) (p : ℤ × ℤ) (hp : p ∈ T d n) : swap p ∈ T d n :=
  (memT hd _).mpr (by
    have h : B d (-1-p.1) = B d p.1 := by
      simp only [B, show (-1-p.1)*(-1-p.1+1)=p.1*(p.1+1) by ring]
    simpa only [swap, h] using (memT hd _).mp hp)

lemma swap_sq (p : ℤ × ℤ) : swap (swap p) = p := by
  simp [swap]

lemma cardT (hd : 0 < d) : 2 * #(S d n) = #(T d n) := by
  have ht := filter_card_add_filter_neg_card_eq_card (s:=T d n) EvenDiff
  have eq : #((T d n).filter EvenDiff) = #((T d n).filter fun p => ¬EvenDiff p) :=
    card_nbij' swap swap
      (fun p hp => mem_filter.mpr ⟨swap_mem hd p (mem_filter.mp hp).1, by
        have h : (p.1-p.2)%2=0 := (mem_filter.mp hp).2
        simp only [EvenDiff,swap]; omega⟩)
      (fun p hp => mem_filter.mpr ⟨swap_mem hd p (mem_filter.mp hp).1, by
        have h : ¬(p.1-p.2)%2=0 := (mem_filter.mp hp).2
        simp only [EvenDiff,swap]; omega⟩)
      (fun p _ => swap_sq p) (fun p _ => swap_sq p)
  rw [cardS hd, two_mul, ← ht, ← eq]

lemma convolution {f g : PS} (a b : ℤ → ℕ) (c e : ℤ → ℤ)
    (hf : ∀ k ≤ n, coeff k f = ∑ x ∈ I n, if k=a x then c x else 0)
    (hg : ∀ k ≤ n, coeff k g = ∑ y ∈ I n, if k=b y then e y else 0) :
    coeff n (f*g) = ∑ p ∈ I n ×ˢ I n,
      if a p.1 + b p.2 = n then c p.1 * e p.2 else 0 := by
  rw [coeff_mul]
  trans ∑ q ∈ antidiagonal n, ∑ p ∈ I n ×ˢ I n,
    if q=(a p.1,b p.2) then c p.1*e p.2 else 0
  · refine sum_congr rfl fun q hq => ?_
    have h := mem_antidiagonal.mp hq
    rw [hf _ (by omega), hg _ (by omega), sum_product]
    rw [sum_mul]
    simp only [mul_sum]
    simp only [ite_mul, zero_mul]
    simp only [mul_ite, mul_zero, Prod.ext_iff, ite_and]
  · rw [sum_comm]
    simp only [sum_ite_eq', mem_antidiagonal]

lemma two_cf (g : PS) (k : ℕ) : coeff k (2*g) = 2 * coeff k g := by
  rw [two_mul, two_mul, map_add]

lemma fix_A (hd : 0 < d) {k : ℕ} (hk : k ≤ n) (x : ℤ) (h : A d x = k) :
    (I n).filter (fun z => k=A d z) = {x,-x} := by
  ext y
  have eq : k = A d y ↔ y=x ∨ y= -x := by
    rw [← h, ← Int.ofNat_inj, intA, intA, mul_right_inj' (show (d:ℤ) ≠ 0 by omega), eq_comm,
      sq_eq_sq_iff_eq_or_eq_neg]
  simp only [mem_filter,mem_insert,mem_singleton]
  exact ⟨fun p => eq.mp p.2, fun p => ⟨bounded hd _ (.inl ((eq.mpr p).symm.le.trans hk)), eq.mpr p⟩⟩

lemma phi_cf (hd : 0 < d) (k : ℕ) (hk : k ≤ n) :
    coeff k (phi d) = ∑ x ∈ I n, if k = A d x then (1:ℤ) else 0 := by
  simp only [phi, map_add, coeff_one, two_cf, coeff_mk, ← sum_filter]
  by_cases h : k=0
  · simp [h,fix_A hd (Nat.zero_le n) 0 (by simp [A]), hd.ne']
  split_ifs with h1
  · obtain ⟨m,hm⟩ := h1
    rw [fix_A hd hk (↑(m+1 : ℕ)) (by simpa [A] using hm.symm), sum_pair (by omega)]
    norm_num
  have empty : (I n).filter (fun x => k=A d x) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
    have e : k = d * x.natAbs^2 := (mem_filter.mp hx).2
    cases t : x.natAbs with
    | zero => simp [t,h] at e
    | succ m => exact h1 ⟨m, by rw [e,t]⟩
  simp [empty]

lemma signA (hd : 0 < d) (x : ℤ) : (-1:ℤ)^(A d x / d) = C x := by
  rw [A, Nat.mul_div_cancel_left _ hd, C]
  rcases Nat.even_or_odd x.natAbs with h|h
  · rw [(h.pow_of_ne_zero (by decide : (2:ℕ) ≠ 0)).neg_one_pow, if_pos (by have := Nat.even_iff.mp h; omega)]
  · rw [(h.pow).neg_one_pow, if_neg (by have := Nat.odd_iff.mp h; omega)]

lemma theta_cf (hd : 0 < d) (k : ℕ) (hk : k ≤ n) :
    coeff k (theta d) = ∑ x ∈ I n, if k = A d x then C x else 0 := by
  have tt : coeff k (theta d) = (-1:ℤ)^(k/d) * coeff k (phi d) := by
    simp only [phi, theta, map_add, coeff_one, two_cf, coeff_mk]
    split_ifs <;> subst_vars <;> simp
    ring
  rw [tt,phi_cf hd k hk,mul_sum]
  exact sum_congr rfl fun i _ => by
    by_cases hi : k=A d i <;> simp [hi,signA hd]
lemma tri (d m : ℕ) : 2*d*(m*(m+1)/2) = B d m := by
  rw [mul_comm 2 d, mul_assoc, Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one m)]
  apply Int.ofNat_inj.mp
  simp only [intB,Nat.cast_mul,Nat.cast_add,Nat.cast_one]

lemma fix_B (hd : 0 < d) {k : ℕ} (hk : k ≤ n) (x : ℤ) (h : B d x = k) :
    (I n).filter (fun z => k=B d z) = {x,-1-x} := by
  ext y
  have eq : k = B d y ↔ y=x ∨ y= -1-x := by
    rw [← h, ← Int.ofNat_inj, intB, intB, mul_right_inj' (show (d:ℤ) ≠ 0 by omega)]
    rw [← sub_eq_zero, show x * (x + 1) - y * (y + 1) = (x-y)*(x+y+1) by ring,
      mul_eq_zero]
    omega
  simp only [mem_filter,mem_insert,mem_singleton]
  exact ⟨fun p => eq.mp p.2, fun p => ⟨bounded hd _ (.inr ((eq.mpr p).symm.le.trans hk)), eq.mpr p⟩⟩

lemma psi_cf (hd : 0 < d) (k : ℕ) (hk : k ≤ n) :
    coeff k (2 * psi (2*d)) = ∑ x ∈ I n, if k = B d x then (1:ℤ) else 0 := by
  simp only [psi,two_cf,coeff_mk,tri,← sum_filter]
  split_ifs with h
  · obtain ⟨m,hm⟩ := h
    rw [fix_B hd hk m hm.symm, sum_pair (by omega)]
    norm_num
  · have empty : (I n).filter (fun x => k=B d x) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun x hx => h ?_
      have e := (mem_filter.mp hx).2
      by_cases h0 : 0 ≤ x
      · exact ⟨x.toNat, by simpa [Int.toNat_of_nonneg h0] using e⟩
      · exact ⟨(-1-x).toNat, by
          rw [Int.toNat_of_nonneg (by omega : 0 ≤ -1-x), e, B, B,
            show (-1-x)*(-1-x+1)=x*(x+1) by ring]⟩
    simp [empty]

lemma psi_shift (hd : 0 < d) (k : ℕ) (hk : k ≤ n) :
    coeff k (X^d * (2 * psi (2*d))) =
      ∑ x ∈ I n, if k = d + B d x then (1:ℤ) else 0 := by
  rw [coeff_X_pow_mul']
  split_ifs with h
  · rw [psi_cf hd _ (show k-d≤n by omega)]
    exact sum_congr rfl fun x _ => if_congr (by omega) rfl rfl
  · exact (sum_eq_zero fun _ _ => if_neg (by omega)).symm

lemma left_cf (hd : 0 < d) (n : ℕ) :
    coeff n (phi d * phi (3*d) - theta d * theta (3*d)) =
      2 * (#(S d n) : ℤ) := by
  have hd3 : 0 < 3*d := by omega
  rw [map_sub,
    convolution (A d) (A (3*d)) (fun _ => 1) (fun _ => 1) (phi_cf hd) (phi_cf hd3),
    convolution (A d) (A (3*d)) C C (theta_cf hd) (theta_cf hd3), ← sum_sub_distrib]
  rw [show 2 * (#(S d n) : ℤ) = ∑ _ ∈ S d n, (2:ℤ) by simp [mul_comm], S, sum_filter]
  refine sum_congr rfl fun p _ => ?_
  unfold C
  split_ifs <;> omega

lemma right_cf (hd : 0 < d) (n : ℕ) :
    coeff n (4 * X^d * psi (2*d) * psi (6*d)) = (#(T d n) : ℤ) := by
  have hd3 : 0 < 3*d := by omega
  rw [show 4 * X^d * psi (2*d) * psi (6*d) =
        X^d * (2 * psi (2*d)) * (2 * psi (2*(3*d))) by rw [show 2*(3*d)=6*d by omega]; ring,
    convolution (fun x => d+B d x) (B (3*d)) (fun _ => 1) (fun _ => 1) (psi_shift hd) (psi_cf hd3)]
  simp [T]

end Lattice

theorem lattice (d : ℕ) (hd : 0 < d) : phi d * phi (3*d) - theta d * theta (3*d) =
    4 * X^d * psi (2*d) * psi (6*d) := by
  ext n
  rw [Lattice.left_cf hd, Lattice.right_cf hd]
  exact_mod_cast Lattice.cardT (n:=n) hd

end
end MST87
