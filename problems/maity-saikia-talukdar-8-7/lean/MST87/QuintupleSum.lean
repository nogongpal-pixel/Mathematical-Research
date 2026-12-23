import MST87.QuintupleNorm
namespace MST87.Seven
noncomputable section
open PowerSeries Finset Euler
namespace Quint
open Lattice

abbrev sg (x : ℤ) : ℤ := (-1:ℤ)^x.natAbs

lemma sg_val (x : ℤ) : sg x = if x%2=0 then 1 else -1 := by
  split_ifs with h
  · exact (show Even x.natAbs from Nat.even_iff.mpr (by omega)).neg_one_pow
  · exact (show Odd x.natAbs from Nat.odd_iff.mpr (by omega)).neg_one_pow

lemma sg_pair (p : ZZ) :
    sg p.1 * sg p.2 =
      (if (p.1+p.2)%2=0 then 1 else 0) - (if (p.1+p.2)%2=1 then 1 else 0) := by
  rw [sg_val,sg_val]
  split_ifs <;> omega

def W (a : ℤ → ℕ) : PS := mk fun n => ∑ z ∈ I n, if n=a z then sg z else 0

lemma boundedW (a : ℤ → ℕ) (ha : ∀ n x, a x ≤ n → x ∈ I n)
    (n k : ℕ) (hk : k ≤ n) :
    coeff k (W a) = ∑ z ∈ I n, if k=a z then sg z else 0 := by
  rw [W,coeff_mk]
  exact sum_subset (fun x hx => mem_Icc.mpr (by have := mem_Icc.mp hx; omega))
    (fun x _ hx => if_neg (fun he => hx (ha _ _ he.ge)))

lemma sum_pair (n : ℕ) (a b : ℤ → ℕ)
    (ha : ∀ n x, a x ≤ n → x ∈ I n) (hb : ∀ n y, b y ≤ n → y ∈ I n) :
    coeff n (W a * W b) = (#(ps n a b 0):ℤ)-#(ps n a b 1) := by
  rw [Lattice.convolution a b sg sg (boundedW a ha n) (boundedW b hb n)]
  rw [ps,ps,← sum_boole, ← sum_boole, ←sum_sub_distrib]
  exact sum_congr rfl fun p _ => by rw [sg_pair,degree]; split_ifs <;> simp_all


lemma W_product {j : ℕ} (hu : j ≤ 3) :
    (W (x1 j) + W (x2 j)) * W (y0 j) = W (x3 j) * W (y0 (2*j)) := by
  ext n
  have hy (k : ℕ) (hk : k≤7) : ∀ n y, y0 k y ≤ n → y ∈ I n :=
    fun n y h => eIn (A:=7) (B:=k) (by decide) hk (by unfold y0 at h; omega)
  rw [add_mul,map_add,sum_pair n (x1 j) _ (fun _ _ => x1_bound hu) (hy j (by omega)),
    sum_pair n (x2 j) _ (fun _ _ => x2_bound hu) (hy j (by omega)),
    sum_pair n (x3 j) _ (fun _ _ h => eIn (A:=3) (B:=1) (by decide) (by decide)
      (by unfold x3 at h; omega)) (hy (2*j) (by omega))]
  change (#(L n j 0):ℤ)-#(L n j 1)+(#(R n j 0)-#(R n j 1)) =
    #(T n j 0)-#(T n j 1)
  rw [cnt1 hu,cnt2 hu,cnt3 hu]
  omega

lemma H_as_W (A B : ℕ) :
    H A B = W (e A B) := by
  ext n
  simp only [coeff_H,W,coeff_mk,I,neg_add,sub_eq_add_neg]

lemma W_stretch {d : ℕ} (hd : 0<d) (a : ℤ → ℕ) (ha : ∀ n x, a x ≤ n → x ∈ I n) :
    stretch d hd (W a) = W (fun x => d*(a x)) := by
  ext n
  rw [coeff_stretch,boundedW a ha n _ (Nat.div_le_self _ _)]
  by_cases h : d ∣ n
  · rcases h with ⟨k,rfl⟩
    simp [W, hd.ne', Nat.mul_div_cancel_left _ hd]
  · simp [W,h,show ∀ x, n ≠ d * a x from fun x hx => h ⟨_,hx⟩]

lemma W_shift (d : ℕ) (a : ℤ → ℕ) (ha : ∀ n x, a x ≤ n → x ∈ I n) :
    X^d * W a = W (fun x => d + a x) := by
  ext n
  rw [coeff_X_pow_mul',boundedW a ha n _ (Nat.sub_le _ _)]
  by_cases h : d ≤ n
  · simp only [if_pos h,W,coeff_mk]
    exact sum_congr rfl fun x _ => by simp only [show n-d=a x ↔ n=d+a x by omega]
  · simp [W,h,show ∀ x, n ≠ d+a x by intro x; omega]

lemma W_hh {j : ℕ} (hu : j≤7) : hh j = W (y0 j) := by
  rw [hh,H_as_W,W_stretch _ _ (fun _ _ => eIn (by decide) hu)]
  rfl

lemma F_as_W : F 1 = W (e 3 1) := by
  ext n
  rw [e_series, boundedW _ (fun _ _ => eIn (A:=3) (B:=1) (by decide) (by decide)) (3*n+2) n (by omega)]
  simp only [I, show ((3*n+2:ℕ):ℤ)+1=((3*n+3:ℕ):ℤ) by omega,sg]

lemma W_x3 (j : ℕ) : W (x3 j) = X^(x1 j 0) * F 1176 := by
  rw [show F 1176=stretch 1176 (by decide) (F 1) from
    (stretch_F 1176 (by decide) 1 (by decide)).symm, F_as_W,
    W_stretch _ _ (fun _ _ => eIn (by decide) (by decide))]
  exact (W_shift (x1 j 0) (fun x => 1176*e 3 1 x) (fun _ _ h => eIn (A:=3) (B:=1) (by decide) (by decide)
    (by dsimp at h; omega))).symm
end Quint
end
end MST87.Seven
