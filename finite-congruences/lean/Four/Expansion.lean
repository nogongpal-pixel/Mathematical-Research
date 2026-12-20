import Four.Reflection
import Four.Jet
import Four.Terminate

/-! Fourth-order expansion of the full family of shifted products. -/
namespace Four.Expansion
noncomputable section

open Finset Reflection Reflection.Local

/-- List all d shifts, keeping each occurrence of a repeated parameter. -/
def deltas (d u : ℕ) : List ℚ :=
  0 :: (2-(d:ℚ)) :: (1+(u:ℚ)) :: (1-(u:ℚ)) :: List.replicate (d-4) 1

lemma length_deltas {d : ℕ} (hd : 5 ≤ d) (u : ℕ) : (deltas d u).length = d := by
  simp only [deltas, List.length_cons, List.length_replicate]
  omega

lemma moment_deltas {d : ℕ} (hd : 5 ≤ d) (u r : ℕ) :
    Jet.moment (deltas d u) r = shifts d u r := by
  simp only [deltas, Jet.moment, shifts, List.map_cons, List.map_replicate, List.sum_cons,
    List.sum_replicate, one_pow, nsmul_eq_mul, Nat.cast_sub (show 4 ≤ d by omega)]
  norm_num
  ring

lemma sum_deltas {d : ℕ} (hd : 5 ≤ d) (u : ℕ) : (deltas d u).sum = 0 := by
  simpa [Jet.moment, first_zero] using moment_deltas hd u 1

variable {R : Type*} [CommRing R]

private def correction (x a b u v : R) := 1 + a*x^2*u + b*x^3*v

private lemma corr_mul (x a b u v s t : R) (hx : x^4 = 0) :
    correction x a b u v * correction x a b s t = correction x a b (u+s) (v+t) := by
  unfold correction
  linear_combination ((a*u+b*v*x)*(a*s+b*t*x)) * hx

private lemma prod_corr (x a b : R) (u v : ℕ → R) (k : ℕ) (hx : x^4 = 0) :
    (∏ j ∈ range k, correction x a b (u j) (v j)) =
      correction x a b (∑ j ∈ range k, u j) (∑ j ∈ range k, v j) := by
  induction k with
  | zero => simp [correction]
  | succ k ih =>
    rw [prod_range_succ, ih, corr_mul _ _ _ _ _ _ _ hx, sum_range_succ, sum_range_succ]

variable [Algebra ℚ R]

/-- Single reciprocal block belonging to j. -/
private def recip (d u : ℕ) (w B x : R) :=
  B^d * correction x (c₂ R d u) (c₃ R d u) (w*B^2) (-w*(1+w)*B^3)

private lemma factor_eq {d : ℕ} (hd : 5 ≤ d) (u : ℕ) (z w N B x : R)
    (hz : (1-z)*N=1) (hw : (1-w)*B=1) (hx : x^4=0) :
    Jet.prod (deltas d u) w (-x) * recip d u w B x = 1 ∧
    Jet.prod (deltas d u) z x * recip d u w B x =
      ((1-z)*B)^d * correction x (c₂ R d u) (c₃ R d u)
        (-z*N^2 + w*B^2) (-z*(1+z)*N^3 + -w*(1+w)*B^3) := by
  constructor
  · have h := Jet.prod_inv (deltas d u) w B x hw hx (sum_deltas hd u)
    rw [length_deltas hd, moment_deltas hd, moment_deltas hd, neg_mul, mul_neg, sub_neg_eq_add] at h
    exact h
  · have h := Jet.prod_eq (deltas d u) z N x hz hx (sum_deltas hd u)
    rw [length_deltas hd, moment_deltas hd, moment_deltas hd] at h
    change Jet.prod (deltas d u) z x =
      (1-z)^d * correction x (c₂ R d u) (c₃ R d u) (-z*N^2) (-z*(1+z)*N^3) at h
    rw [h, recip, mul_mul_mul_comm, ← mul_pow, corr_mul _ _ _ _ _ _ _ hx]

/-- The four-jet identity for an arbitrary finite set of paired blocks. -/
lemma many {d : ℕ} (hd : 5 ≤ d) (u k : ℕ) (z w N B : ℕ → R) (x T h : R)
    (hz : ∀ j < k, (1-z j)*N j=1) (hw : ∀ j < k, (1-w j)*B j=1) (hx : x^4=0)
    (ht : T * (∏ j ∈ range k, Jet.prod (deltas d u) (w j) (-x)) =
      h * (∏ j ∈ range k, Jet.prod (deltas d u) (z j) x)) :
    T = h * (∏ j ∈ range k, (1-z j)*B j)^d *
      (1 + c₂ R d u*x^2*(∑ j ∈ range k, (-(z j)*(N j)^2 + w j*(B j)^2)) +
        c₃ R d u*x^3*(∑ j ∈ range k, (-(z j)*(1+z j)*(N j)^3 + -(w j)*(1+w j)*(B j)^3))) := by
  let r := fun j => recip d u (w j) (B j) x
  let a := fun j => -(z j)*(N j)^2 + w j*(B j)^2
  let b := fun j => -(z j)*(1+z j)*(N j)^3 + -(w j)*(1+w j)*(B j)^3
  have hi : (∏ j ∈ range k, Jet.prod (deltas d u) (w j) (-x)) * (∏ j ∈ range k, r j) = 1 := by
    rw [← prod_mul_distrib]
    apply prod_eq_one
    intro j hj
    exact (factor_eq hd u _ _ _ _ _ (hz j (mem_range.mp hj)) (hw j (mem_range.mp hj)) hx).1
  have hv : (∏ j ∈ range k, Jet.prod (deltas d u) (z j) x) * (∏ j ∈ range k, r j) =
      (∏ j ∈ range k, (1-z j)*B j)^d *
        correction x (c₂ R d u) (c₃ R d u) (∑ j ∈ range k, a j) (∑ j ∈ range k, b j) := by
    rw [← prod_mul_distrib, ← prod_corr x _ _ a b _ hx, ← prod_pow, ← prod_mul_distrib]
    apply prod_congr rfl
    intro j hj
    exact (factor_eq hd u _ _ _ _ _ (hz j (mem_range.mp hj)) (hw j (mem_range.mp hj)) hx).2
  have he := congrArg (· * ∏ j ∈ range k, r j) ht
  dsimp only at he
  rw [mul_assoc, hi, mul_one, mul_assoc, hv, ← mul_assoc] at he
  exact he

variable {x q A C : R} {B N : ℕ → R} {n d D M : ℕ} {T : ℕ → ℕ → R}

/-- The cleared defining equation for a shifted term. We do not divide in the local ring. -/
def Term (x q A C : R) (d D u k : ℕ) (t : R) : Prop :=
  t * (∏ j ∈ range k, Jet.prod (deltas d u) ((q^d)^(j+1)) (-x)) =
  (1-A*(q^d)^(2*k))*C*(q^d)^(D*k) *
    (∏ j ∈ range k, Jet.prod (deltas d u) (A*(q^d)^j) x)

/-- The exact local Taylor expansion, with no assumptions on the linear,
quadratic or cubic coefficients. -/
theorem jet_eq (hd : 5 ≤ d) (hx : x^4=0) {u k : ℕ} {t : R}
    (hu : ∀ j < k, (1-A*(q^d)^j)*N j=1)
    (hl : ∀ j < k, (1-(q^d)^(j+1))*B j=1)
    (ht : Term x q A C d D u k t) :
    t = W₀ q A C B d D k + c₂ R d u*x^2*(W₀ q A C B d D k*U₀ q A B N d k) +
      c₃ R d u*x^3*(W₀ q A C B d D k*V₀ q A B N d k) := by
  have h := many hd u k (fun j => A*(q^d)^j) (fun j => (q^d)^(j+1)) N B x t
    ((1-A*(q^d)^(2*k))*C*(q^d)^(D*k)) hu hl hx ht
  change t = W₀ q A C B d D k *
    (1+c₂ R d u*x^2*U₀ q A B N d k+c₃ R d u*x^3*V₀ q A B N d k) at h
  rw [h]
  ring

variable {K : Type*} [Field K] [CharZero K] {Q : K} {ev : R →+* K}

/-- Both truncations vanish in the ring modulo x⁴, given the two terminating
sums and the cleared definitions of their terms. -/
theorem both (a : Data Q n d D M) (hx : x^4=0)
    (hk : ∀ t : R, ev t = 0 → x ∣ t) (hb : ev (q^d) = Q) (hs : ev A = (Q^M)⁻¹)
    (hc : (1-q)*C=1) (hl : ∀ j : ℕ, j+1 < n → (1-(q^d)^(j+1))*B j = 1)
    (hu : ∀ j < M, (1-A*(q^d)^j)*N j=1)
    (ht : ∀ u ≤ 1, ∀ k ≤ M, Term x q A C d D u k (T u k))
    (hz : ∀ u ≤ 1, (∑ k ∈ range (M+1), T u k) = 0) :
    (∑ k ∈ range (M+1), W₀ q A C B d D k) = 0 ∧
    (∑ k ∈ range n, W₀ q A C B d D k) = 0 := by
  have h : Input ev x q A C Q B N n d D M T := by
    refine ⟨hk,hb,hs,hc,hl,hu,hz,?_⟩
    intro u h₁ k h₂
    have h₃ := a.small
    rw [jet_eq (B:=B) (N:=N) a.low hx (fun j hj => hu j (by omega))
      (fun j hj => hl j (by omega)) (ht u h₁ k h₂), sub_self]
    exact dvd_zero _
  simpa only [hx, zero_dvd_iff] using Local.both a h

/-- The same factors ordered by shift, using y = qⁿ, v = q⁻ⁿ. -/
def shiftedProd (Q A t : R) (k : ℕ) := ∏ j ∈ range k, (1-A*Q^j*t)

def block (Q A y v : R) (d u k : ℕ) :=
  shiftedProd Q A 1 k * shiftedProd Q A (v^(d-2)) k *
    (shiftedProd Q A (y*y^u) k * shiftedProd Q A (y*v^u) k * shiftedProd Q A y k ^ (d-4))

private lemma exp_zero : Jet.exp3 (0:R) = 1 := by simp [Jet.exp3]

private lemma exp_nat (x : R) (hx : x^4 = 0) (j : ℕ) :
    Jet.exp3 ((j:R)*x) = Jet.exp3 x ^ j := by
  induction j with
  | zero => simp [exp_zero]
  | succ j ih =>
    have h := Jet.exp3_mul (j:R) 1 x hx
    rw [one_mul, ih] at h
    rw [Nat.cast_succ, add_mul, one_mul, ← h, pow_succ]

private lemma exp_minus (x : R) (hx : x^4 = 0) (j : ℕ) :
    Jet.exp3 (-(j:R)*x) = Jet.exp3 (-x) ^ j := by
  rw [neg_mul, ← mul_neg, exp_nat _ (by rw [show (-x)^4=x^4 by ring,hx])]

private lemma block_factor (hd : 5 ≤ d) (hx : x^4 = 0) (u : ℕ) (z : R) :
    Jet.prod (deltas d u) z x =
      (1-z*1) * (1-z*(Jet.exp3 (-x))^(d-2)) *
        ((1-z*(Jet.exp3 x*Jet.exp3 x^u)) * (1-z*(Jet.exp3 x*Jet.exp3 (-x)^u)) *
        (1-z*Jet.exp3 x)^(d-4)) := by
  have hE : algebraMap ℚ R (2-(d:ℚ)) = -((d-2:ℕ):R) := by
    rw [map_sub, map_ofNat, map_natCast, Nat.cast_sub (by omega : 2 ≤ d), Nat.cast_two, neg_sub]
  have h₁ := Jet.exp3_mul 1 (u:R) x hx
  rw [one_mul, exp_nat _ hx] at h₁
  have h₂ := Jet.exp3_mul 1 (-(u:R)) x hx
  rw [one_mul, exp_minus _ hx] at h₂
  have hp : algebraMap ℚ R (1+(u:ℚ))*x = x+(u:R)*x := by
    rw [map_add, map_one, map_natCast, add_mul, one_mul]
  have hm : algebraMap ℚ R (1-(u:ℚ))*x = x+(-(u:R))*x := by
    rw [map_sub, map_one, map_natCast, sub_eq_add_neg, add_mul, one_mul]
  simp only [Jet.prod, deltas, List.map_cons, List.map_replicate, List.prod_cons,
    List.prod_replicate, hE, map_zero, zero_mul, exp_zero, map_one, one_mul, hp, hm,
    exp_minus _ hx, ← h₁, ← h₂, mul_assoc]

theorem block_eq (hd : 5 ≤ d) (hx : x^4 = 0) (u k : ℕ) (Q A : R) :
    (∏ j ∈ range k, Jet.prod (deltas d u) (A*Q^j) x) =
      block Q A (Jet.exp3 x) (Jet.exp3 (-x)) d u k := by
  simp only [block_factor hd hx, block, shiftedProd, prod_mul_distrib, prod_pow]

/-- The product equation can be supplied in the order of the original shifted
Pochhammer symbols. The only coordinate equation needed is y = exp₃(x). -/
theorem term_of_block (hd : 5 ≤ d) (hx : x^4=0) {u k : ℕ} {t : R}
    (ht : t * block (q^d) (q^d) (Jet.exp3 (-x)) (Jet.exp3 x) d u k =
      (1-A*(q^d)^(2*k))*C*(q^d)^(D*k)*block (q^d) A (Jet.exp3 x) (Jet.exp3 (-x)) d u k) :
    Term x q A C d D u k t := by
  have hn : (-x)^4 = 0 := by rw [show (-x)^4=x^4 by ring,hx]
  unfold Term
  simp only [pow_succ' (q^d), block_eq hd hx, block_eq hd hn, neg_neg]
  exact ht


section Transfer
open Terminate

variable {F : Type*} [Field F] {S : Type*} [CommRing S]

omit [Algebra ℚ R] in
lemma map_block (π : S →+* R) (Q A y v : S) (d u k : ℕ) :
    π (block Q A y v d u k) = block (π Q) (π A) (π y) (π v) d u k := by
  simp only [block, shiftedProd, map_mul, map_sub, map_pow, map_one, map_prod]

private lemma shiftedP (Q A t : F) (k : ℕ) :
    shiftedProd Q A t k = P Q (A*t) k := by
  apply prod_congr rfl
  intro i _
  rw [mul_right_comm]

private lemma ratio_shift (Q A t s : F) (k : ℕ) (h : t*s=1) :
    ratio Q A t k = shiftedProd Q A t k / shiftedProd Q Q s k := by
  rw [ratio, shiftedP, shiftedP, div_eq_mul_inv Q, eq_inv_of_mul_eq_one_right h]

/-- Reorder the field expression into the same two blocks as in the jet ring. -/
theorem specialized_eq {m : ℕ} (hd : d = 2*m+5) (Q A y v : F) (hy : y*v=1) (D u k : ℕ) :
    specialized Q A (v^(d-2)) y D m u k =
      (1-A*Q^(2*k))*Q^(D*k)*(block Q A y v d u k / block Q Q v y d u k) := by
  have hs (n : ℕ) : y^n*v^n=1 := by rw [← mul_pow,hy,one_pow]
  have he : v^(d-2)*y^(d-2)=1 := by rw [mul_comm]; exact hs _
  have hp : (y*y^u)*(v*v^u)=1 := by rw [mul_mul_mul_comm, hy, hs, one_mul]
  have hm : (y*v^u)*(v*y^u)=1 := by rw [mul_mul_mul_comm, hy, mul_comm (v^u), hs, one_mul]
  have hv : y/y^u = y*v^u := by
    rw [div_eq_mul_inv, ← eq_inv_of_mul_eq_one_right (hs u)]
  rw [specialized, hv, ratio_shift _ _ _ _ _ (one_mul (1:F)), ratio_shift _ _ _ _ _ he,
    ratio_shift _ _ _ _ _ hp, ratio_shift _ _ _ _ _ hm, ratio_shift _ _ _ _ _ hy,
    block, block, show d-4=2*m+1 by omega, div_pow,
    div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, mul_assoc, div_mul_div_comm]

private lemma inverse_exp {y v : R} (h : y*v = 1) (hx : x^4=0) (hy : y = Jet.exp3 x) :
    v = Jet.exp3 (-x) := by
  have he := Jet.exp3_mul 1 (-1) x hx
  rw [one_mul, neg_one_mul, add_neg_cancel, exp_zero, ← hy] at he
  rw [← one_mul v, ← he, mul_right_comm, h, one_mul]

private lemma den_nonzero (ev : R →+* K) (hx : x^4=0) (hd : 5 ≤ d) (u k : ℕ)
    (hl : ∀ j < k, (1-(q^d)^(j+1))*B j = 1) :
    block (q^d) (q^d) (Jet.exp3 (-x)) (Jet.exp3 x) d u k ≠ 0 := by
  have hn : (-x)^4 = 0 := by rw [show (-x)^4=x^4 by ring,hx]
  have h := block_eq hd hn u k (q^d) (q^d)
  rw [neg_neg] at h
  rw [← h]
  intro h0
  have hi : (∏ j ∈ range k, Jet.prod (deltas d u) ((q^d)*(q^d)^j) (-x)) *
      (∏ j ∈ range k, recip d u ((q^d)^(j+1)) (B j) x) = 1 := by
    rw [← prod_mul_distrib]
    apply prod_eq_one
    intro j hj
    rw [← pow_succ']
    exact (factor_eq hd u 0 _ 1 _ x (by simp) (hl j (mem_range.mp hj)) hx).1
  rw [h0, zero_mul] at hi
  have he := congrArg ev hi
  rw [map_zero, map_one] at he
  exact zero_ne_one he

/-- Transfer one specialized summand from a field of fractions to the jet
ring by clearing its denominator before applying the projection π. -/
theorem transfer (ι : S →+* F) (π : S →+* R) (hi : Function.Injective ι)
    (ev : R →+* K) {m u k : ℕ} (hd : d = 2*m+5) (hx : x^4=0)
    {q₀ A₀ C₀ y v t : S} (hv : y*v = 1) (hy : π y = Jet.exp3 x)
    (hl : ∀ j < k, (1-(π q₀^d)^(j+1))*B j = 1)
    (ht : ι t = ι C₀ * specialized (ι q₀^d) (ι A₀) (ι v^(d-2)) (ι y) D m u k) :
    Term x (π q₀) (π A₀) (π C₀) d D u k (π t) := by
  have hd' : 5 ≤ d := by omega
  have hπ : π v = Jet.exp3 (-x) :=
    inverse_exp (by rw [← map_mul, hv, map_one]) hx hy
  have hι : ι y * ι v = 1 := by rw [← map_mul, hv, map_one]
  have hden : block (ι q₀^d) (ι q₀^d) (ι v) (ι y) d u k ≠ 0 := by
    intro h
    have h0 : block (q₀^d) (q₀^d) v y d u k = 0 := by
      apply hi
      rw [map_block, map_pow, map_zero, h]
    have hn := congrArg π h0
    rw [map_block, map_pow, hπ, hy, map_zero] at hn
    exact den_nonzero ev hx hd' u k hl hn
  have hc : t * block (q₀^d) (q₀^d) v y d u k =
      (1-A₀*(q₀^d)^(2*k))*C₀*(q₀^d)^(D*k)*block (q₀^d) A₀ y v d u k := by
    apply hi
    simp only [map_mul, map_pow, map_block, map_sub, map_one]
    rw [ht, specialized_eq hd _ _ _ _ hι, mul_assoc, mul_assoc, div_mul_cancel₀ _ hden]
    ring
  apply term_of_block hd' hx
  have he := congrArg π hc
  simpa only [map_mul, map_block, map_pow, map_one, map_sub, hπ, hy] using he

/-- Field conditions for the two terminating identities, with d = 2m+5 and
L = 2l+1. They specify only parameters, nodes and nonvanishing denominators. -/
structure GasperData (Q A y v w : F) (d D M m l : ℕ) : Prop where
  ne : Q ≠ 0
  nodes : Set.InjOn (node Q A) (range (M+1))
  balance : M = D + (2*m+3)*l
  pos : 0 < D
  stop : A*v^(d-2) = (Q^M)⁻¹
  pair : A*y*y = Q^(2*l+1)
  last : A*y*w = Q^(l+1)
  cancel : A*w = Q/w
  main : ∀ k ≤ M, P Q Q k * P Q (A*Q^(M+1)) k ≠ 0
  denom : ∀ u ≤ 1, ∀ i ∈ range (m+2), ∀ k ≤ M,
      P Q (Q/Y y u i) k * P Q (Q/Z y w m u i) k ≠ 0

/-- From the field interpolation identity to both local congruences. S models the
local ring, F its fraction field, R its quotient modulo x⁴, and K its residue field.
The map ι identifies each lift T₀ with an explicit summand in F. -/
theorem both_of_field (ι : S →+* F) (π : S →+* R) (hi : Function.Injective ι)
    {m l : ℕ} {w : F} {q₀ A₀ C₀ y v : S} {T₀ : ℕ → ℕ → S}
    (a : Data Q n d D M) (hd : d = 2*m+5)
    (g : GasperData (ι q₀^d) (ι A₀) (ι y) (ι v) w d D M m l)
    (hv : y*v = 1) (hy : π y = Jet.exp3 x) (hx : x^4=0)
    (hk : ∀ t : R, ev t = 0 → x ∣ t) (hb : ev (π q₀^d) = Q) (hs : ev (π A₀) = (Q^M)⁻¹)
    (hc : (1-π q₀)*π C₀=1) (hl : ∀ j : ℕ, j+1 < n → (1-(π q₀^d)^(j+1))*B j = 1)
    (hu : ∀ j < M, (1-π A₀*(π q₀^d)^j)*N j=1)
    (ht : ∀ u ≤ 1, ∀ k ≤ M, ι (T₀ u k) =
      ι C₀ * specialized (ι q₀^d) (ι A₀) (ι v^(d-2)) (ι y) D m u k) :
    (∑ k ∈ range (M+1), W₀ (π q₀) (π A₀) (π C₀) B d D k) = 0 ∧
    (∑ k ∈ range n, W₀ (π q₀) (π A₀) (π C₀) B d D k) = 0 := by
  refine both (T := fun u k => π (T₀ u k)) a hx hk hb hs hc hl hu ?_ ?_
  · intro u hu' k hk'
    have hmn := a.small
    exact transfer (B := B) ι π hi ev hd hx hv hy
      (fun j hj => hl j (by omega)) (ht u hu' k hk')
  intro u hu'
  have hz := two_shifts g.ne g.nodes g.balance g.pos g.stop g.pair g.last g.cancel g.main g.denom u hu'
  have hz' : (∑ k ∈ range (M+1), T₀ u k) = 0 := by
    apply hi
    rw [map_sum, map_zero]
    calc
      _ = ∑ k ∈ range (M+1), ι C₀ *
          specialized (ι q₀^d) (ι A₀) (ι v^(d-2)) (ι y) D m u k :=
        sum_congr rfl (fun k h => ht u hu' k (Nat.le_of_lt_succ (mem_range.mp h)))
      _ = 0 := by rw [← mul_sum, hz, mul_zero]
  rw [← map_sum, hz', map_zero]

end Transfer
end
end Four.Expansion
