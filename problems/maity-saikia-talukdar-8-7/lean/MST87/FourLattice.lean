import MST87.Lattice
import MST87.Twist

/-!
The four signed triangular variables x correspond to the four odd coordinates 2x+1.
The map mul3 acts on the odd coordinates by an integral similitude of norm 3.
The four sign choices s0=id, s1, s2, s3 give four images. An elementary enumeration
of 81 residue tuples proves that every point of degree 3n+2 belongs to one image,
except the tuple with all coordinates ≡ 1 modulo 3, which belongs to all four.
Its contribution yields the term with psi 3 in psi_four.
-/

namespace MST87
noncomputable section
open PowerSeries Finset
open scoped Classical

namespace FourLattice
open Lattice
abbrev Q := (ℤ × ℤ) × (ℤ × ℤ)
def form (d : ℕ) (p : Q) : ℕ :=
  (B d p.1.1 + B d p.1.2) + (B d p.2.1 + B d p.2.2)
def box (n : ℕ) := I n ×ˢ I n
def reps (d n : ℕ) := (box n ×ˢ box n).filter fun p => form d p = n
def mul3 : Q → Q
  | ((a,b),(c,d)) => ((a+b+c+1,-a+b+d),(-a+c-d-1,-b+c+d))
def div3 : Q → Q
  | ((a,b),(c,d)) => (((a-b-c-2)/3,(a+b-d-1)/3),((a+c+d)/3,(b-c+d-1)/3))
def plane : Q → Prop
  | ((a,b),(c,d)) => (a-b-c-2)%3=0 ∧ (a+b-d-1)%3=0
def triple : Q → Prop
  | ((a,b),(c,d)) => a%3=1 ∧ b%3=1 ∧ c%3=1 ∧ d%3=1

def j (x : ℤ) := -1-x
def s1 : Q → Q
  | ((a,b),(c,d)) => ((a,j b),(j c,d))
def s2 : Q → Q
  | ((a,b),(c,d)) => ((a,j b),(c,j d))
def s3 : Q → Q
  | ((a,b),(c,d)) => ((a,b),(j c,j d))

instance decidPlane : DecidablePred plane := by
  rintro ⟨⟨a,b⟩,c,d⟩
  unfold plane
  infer_instance

instance decidTriple : DecidablePred triple := by
  rintro ⟨⟨a,b⟩,c,d⟩
  unfold triple
  infer_instance

def w (p : Q) : ℕ := if plane p then 1 else 0

def weight (p : Q) := w p + w (s1 p) + w (s2 p) + w (s3 p)
def wt (p : Q) : ℕ := if triple p then 1 else 0
def N (x : ℤ) := x * (x+1)
def NN (p : Q) := N p.1.1 + N p.1.2 + N p.2.1 + N p.2.2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
lemma small :
    ∀ a b c d : Fin 3, let p : Q := (((a.val:ℤ),b.val),(c.val,d.val));
                        (NN p)%3=2 → weight p = 1 + 3*wt p := by
  decide +kernel

def reduce : Q → Q
  | ((a,b),(c,d)) => ((a%3,b%3),(c%3,d%3))

lemma reduce_N (x : ℤ) : N (x%3) % 3 = N x %3 := by
  simp only [N, Int.mul_emod x (x+1) 3, Int.mul_emod (x%3) (x%3+1) 3, Int.emod_emod]
  rw [show (x%3+1)%3=(x+1)%3 by omega]

lemma reduce_all (p : Q) : NN (reduce p) %3 = NN p %3 := by
  rcases p with ⟨⟨a,b⟩,c,d⟩
  simp only [NN,reduce]
  have ha := reduce_N a
  have hb := reduce_N b
  have hc := reduce_N c
  have hd := reduce_N d
  omega

lemma reduce_wt (p : Q) : wt (reduce p) = wt p := by
  rcases p with ⟨⟨a,b⟩,c,d⟩
  unfold wt
  exact if_congr (by simp [triple,reduce]) rfl rfl

lemma reduce_w (p : Q) : weight (reduce p) = weight p := by
  rcases p with ⟨⟨a,b⟩,c,d⟩
  simp only [weight,w,s1,s2,s3,reduce]
  refine congrArg₂ (·+·) (congrArg₂ (·+·) (congrArg₂ (·+·) ?_ ?_) ?_) ?_
  all_goals exact if_congr (by simp only [plane,j]; omega) rfl rfl

def res (x : ℤ) : Fin 3 := ⟨(x%3).toNat,by omega⟩

lemma table (p : Q) (h : NN p %3=2) : weight p = 1 + 3*wt p := by
  rw [← reduce_w, ← reduce_wt, ← reduce_all] at *
  have e (x : ℤ) : ((res x).val:ℤ) = x%3 := by simp [res,Int.toNat_of_nonneg (show 0≤ x%3 by omega)]
  rcases p with ⟨⟨a,b⟩,c,d⟩
  have r := small (res a) (res b) (res c) (res d)
  simp only [e] at r
  exact r h

lemma form_int (d : ℕ) (p : Q) : (form d p : ℤ) = d * NN p := by
  simp only [form,NN,N,Nat.cast_add,intB]
  ring

lemma mem {d n : ℕ} (hd : 0 < d) (p : Q) : p ∈ reps d n ↔ form d p = n := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_,h⟩⟩
  unfold form at h
  exact mem_product.mpr ⟨mem_product.mpr ⟨bounded hd _ (.inr (by omega)),
    bounded hd _ (.inr (by omega))⟩,mem_product.mpr ⟨bounded hd _ (.inr (by omega)),
    bounded hd _ (.inr (by omega))⟩⟩

lemma mult (p : Q) : NN (mul3 p) = 3*NN p+2 := by
  rcases p with ⟨⟨a,b⟩,c,d⟩
  simp only [mul3, NN, N]
  ring

lemma pl_mem (p : Q) : plane (mul3 p) := by
  rcases p with ⟨⟨a,b⟩,c,d⟩
  simp only [mul3,plane]
  omega

lemma div_mul (p : Q) : div3 (mul3 p) = p := by
  rcases p with ⟨⟨a,b⟩,c,d⟩
  simp only [mul3, div3, Prod.mk.injEq]
  omega

lemma mul_div (p : Q) (hp : plane p) : mul3 (div3 p) = p := by
  rcases p with ⟨⟨a,b⟩,c,d⟩
  simp only [mul3, div3, Prod.mk.injEq,plane] at *
  omega

lemma mem_one {n : ℕ} (p : Q) : p ∈ reps 1 n ↔ NN p = n := by
  rw [mem (by decide), ← Int.ofNat_inj, form_int, Nat.cast_one,one_mul]

lemma count_w (n : ℕ) : ∑ p ∈ reps 1 (3*n+2), w p = #(reps 1 n) := by
  rw [show (∑ p ∈ reps 1 (3*n+2), w p) = #((reps 1 (3*n+2)).filter plane) by
    simp [w]]
  refine (card_nbij' mul3 div3 ?_ ?_ (fun p _ => div_mul p)
    (fun p hp => mul_div p (mem_filter.mp hp).2)).symm
  · intro p hp
    have h := (mem_one p).mp hp
    exact mem_filter.mpr ⟨(mem_one _).mpr (by rw [mult,h]; omega), pl_mem p⟩
  · intro p hp
    have h := (mem_one p).mp (mem_filter.mp hp).1
    have h' := mult (div3 p)
    rw [mul_div p (mem_filter.mp hp).2] at h'
    exact (mem_one _).mpr (by omega)

lemma flip (s : Q → Q) (hs : ∀ p, NN (s p) = NN p) (hi : ∀ p, s (s p) = p) (n : ℕ) :
    ∑ p ∈ reps 1 (3*n+2), w (s p) = #(reps 1 n) := by
  have m (p : Q) (h : p ∈ reps 1 (3*n+2)) : s p ∈ reps 1 (3*n+2) := by
    rwa [mem_one,hs,← mem_one]
  rw [← count_w n]
  exact sum_nbij' s s m m (fun p _ => hi p) (fun p _ => hi p) (fun _ _ => rfl)

lemma N_j (x : ℤ) : N (j x) = N x := by
  simp only [j,N]
  ring
lemma j_j (x : ℤ) : j (j x) = x := by simp [j]

lemma count (n : ℕ) : #(reps 1 (3*n+2)) + 3 * #(filter triple (reps 1 (3*n+2))) =
    4 * #(reps 1 n) := by
  have h1 := flip s1 (by rintro ⟨⟨a,b⟩,c,d⟩; simp [s1,NN,N_j])
    (by rintro ⟨⟨a,b⟩,c,d⟩; simp [s1,j_j]) n
  have h2 := flip s2 (by rintro ⟨⟨a,b⟩,c,d⟩; simp [s2,NN,N_j])
    (by rintro ⟨⟨a,b⟩,c,d⟩; simp [s2,j_j]) n
  have h3 := flip s3 (by rintro ⟨⟨a,b⟩,c,d⟩; simp [s3,NN,N_j])
    (by rintro ⟨⟨a,b⟩,c,d⟩; simp [s3,j_j]) n
  have he : (∑ p ∈ reps 1 (3*n+2), weight p) =
      ∑ p ∈ reps 1 (3*n+2), (1 + 3*wt p) :=
    sum_congr rfl fun p hp => table p (by have := (mem_one p).mp hp; omega)
  simp only [weight, sum_add_distrib, ← mul_sum, count_w n, h1, h2, h3] at he
  simp [wt] at he
  exact he.symm.trans (by ring)

def up : Q → Q
  | ((a,b),(c,d)) => ((3*a+1,3*b+1),(3*c+1,3*d+1))
def down : Q → Q
  | ((a,b),(c,d)) => ((a/3,b/3),(c/3,d/3))

lemma trip_up (p : Q) : triple (up p) := by
  rcases p with ⟨⟨a,b⟩,c,d⟩
  simp only [triple,up]
  omega

lemma up_down (p : Q) (h : triple p) : up (down p) = p := by
  rcases p with ⟨⟨a,b⟩,c,d⟩
  simp only [triple,up,down, Prod.mk.injEq] at *
  omega

lemma down_up (p : Q) : down (up p) = p := by
  rcases p with ⟨⟨a,b⟩,c,d⟩
  simp only [up,down, Prod.mk.injEq]
  omega

lemma n_up (p : Q) : NN (up p) = 9 * NN p + 8 := by
  rcases p with ⟨⟨a,b⟩,c,d⟩
  simp only [NN,N,up]
  ring

lemma count_triple (n : ℕ) :
    #(filter triple (reps 1 (3*(n+2)+2))) = #(reps 3 n) := by
  have h (p : Q) : p ∈ reps 3 n ↔ up p ∈ reps 1 (3*(n+2)+2) := by
    rw [mem (by decide), ← Int.ofNat_inj, form_int, mem_one, n_up]
    omega
  refine (card_nbij' up down
    (fun p hp => mem_filter.mpr ⟨(h p).mp hp,trip_up p⟩)
    ?_ (fun p _ => down_up p) (fun p hp => up_down p (mem_filter.mp hp).2)).symm
  intro p hp
  change down p ∈ reps 3 n
  rw [h,up_down p (mem_filter.mp hp).2]
  exact (mem_filter.mp hp).1

lemma zero_triple : filter triple (reps 1 2) = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
  have h := (mem_one p).mp (mem_filter.mp hp).1
  have u := n_up (down p)
  rw [up_down p (mem_filter.mp hp).2] at u
  omega

lemma conv {α : Type} {s : Finset α} {n : ℕ} {f : PS} (a : α → ℕ)
    (hf : ∀ k ≤ n, coeff k f = ∑ x ∈ s, if k=a x then (1:ℤ) else 0) :
    coeff n (f*f) = ∑ p ∈ s ×ˢ s, if a p.1 + a p.2 = n then (1:ℤ) else 0 := by
  rw [coeff_mul]
  trans ∑ q ∈ antidiagonal n, ∑ p ∈ s ×ˢ s,
    if q=(a p.1,a p.2) then (1:ℤ) else 0
  · refine sum_congr rfl fun q hq => ?_
    have h := mem_antidiagonal.mp hq
    rw [hf _ (by omega), hf _ (by omega), sum_product]
    rw [sum_mul]
    simp only [mul_sum]
    simp only [ite_mul, zero_mul]
    simp only [mul_ite, mul_zero, Prod.ext_iff, ite_and, one_mul]
  · rw [sum_comm]
    simp only [sum_ite_eq', mem_antidiagonal]


lemma square (d n : ℕ) (hd : 0 < d) (k : ℕ) (hk : k ≤ n) :
    coeff k ((2 * psi (2*d))^2) =
      ∑ p ∈ box n, if k=B d p.1+B d p.2 then (1:ℤ) else 0 := by
  rw [pow_two]
  have h (i : ℕ) (hi : i ≤ k) := psi_cf hd i (hi.trans hk)
  simpa only [box, eq_comm (a:=k)] using
    conv (s:=I n) (n:=k) (a:=B d) h

lemma card_psi (d n : ℕ) (hd : 0 < d) :
    (#(reps d (2*n)) : ℤ) = 16 * coeff n (psi d ^ 4) := by
  have h := conv (fun p : ℤ × ℤ => B d p.1 + B d p.2) (square d (2*n) hd)
  have t : (2 * psi (2*d))^2 * (2 * psi (2*d))^2 =
      16 * stretch 2 (by decide) (psi d ^ 4) := by
    rw [map_pow, stretch_psi _ _ _ hd]
    ring
  rw [t,show (16:PS) = PowerSeries.C (16:ℤ) by simp,coeff_C_mul,
    coeff_stretch, if_pos (dvd_mul_right 2 n), Nat.mul_div_cancel_left n (by decide : 0 < 2)] at h
  simpa [reps,form] using h.symm

lemma card_shift (n : ℕ) :
    (#(filter triple (reps 1 (3*(2*n)+2))) : ℤ) = 16 * coeff n (X * psi 3 ^ 4) := by
  cases n with
  | zero => simp [zero_triple]
  | succ n =>
    rw [show 2*(n+1)=2*n+2 by omega, count_triple,card_psi 3 n (by decide), coeff_succ_X_mul]

end FourLattice

theorem psi_four (n : ℕ) : coeff (3*n+1) (psi 1^4) =
    4 * coeff n (psi 1^4) - 3 * coeff n (X * psi 3 ^ 4) := by
  have h := congrArg (fun m : ℕ => (m:ℤ)) (FourLattice.count (2*n))
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,FourLattice.card_shift] at h
  rw [show 3*(2*n)+2=2*(3*n+1) by omega, FourLattice.card_psi 1 _ (by decide),
    FourLattice.card_psi 1 n (by decide)] at h
  omega

end
end MST87
