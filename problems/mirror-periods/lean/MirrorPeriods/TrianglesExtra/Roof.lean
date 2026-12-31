module

public import MirrorPeriods.TrianglesExtra.Covered

/-!
# Total area under the row degrees and the sum of required orders
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Triangles.ZM

structure Stair (a b w : ℕ) (L R : Multiset ℕ) : Prop where
  sides : Sides a b
  residue : b = w*a+1
  lp : Positive L
  rp : Positive R
  left : L.sum = a
  right : R.sum = b
  max : largest R ≤ a
  energy : squares L + squares R = (a:ℤ)*b+1
  bound : ∀ k : ℕ, needs L k ≤ (band a b w R k).card

variable {n m u v : V} {f g h : LP} {a b k l x y : ℕ} {L R : Multiset ℕ} {c p : ℤ}
variable {i j d : ℤ} {r w : ℕ}
theorem Realized.stair (h : Realized a b L R) (s : Sides a b) (he : b = w*a+1) :
    Stair a b w L R := by
  obtain ⟨g,hg⟩ := h.folded s he
  obtain ⟨f,t,hf,rfl,rfl⟩ := h
  have hp := t.path s hf
  refine ⟨s,he,parts_pos _ _,parts_pos _ _,t.vert_size s hp,t.hor_size s hp,?_,
    t.energy s hp,hg.band_bound⟩
  have hh := hp.largest_le prim_ey (by rw [t.Wy s]; exact s.apos)
  rw [t.Wy s] at hh
  omega

theorem linear_sum (k : ℕ) :
    2 * (∑ j ∈ range k, (j:ℤ)) = (k:ℤ)*((k:ℤ)-1) := by
  induction k
  · simp
  case succ k ih =>
  rw [sum_range_succ,mul_add,ih,Nat.cast_succ]
  ring

theorem truncated_sum (h : x ≤ k) :
    2 * (∑ j ∈ range k, ((x-j:ℕ):ℤ)) = (x:ℤ)^2 + x := by
  have he : ∑ j ∈ range x, ((x-j:ℕ):ℤ) = ∑ j ∈ range k, ((x-j:ℕ):ℤ) := by
    apply sum_subset (range_mono h)
    intro i _ hi
    rw [mem_range] at hi
    rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero]
  rw [← he]
  have hh : ∑ j ∈ range x, ((x-j:ℕ):ℤ) = ∑ j ∈ range x, ((x:ℤ)-j) :=
    sum_congr rfl (fun i hi => Nat.cast_sub (mem_range.mp hi).le)
  rw [hh,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_sub,linear_sum]
  ring

theorem needs_sum (hl : largest L ≤ k) :
    2 * (∑ j ∈ range k, (needs L j:ℤ)) = squares L + (L.sum:ℤ) := by
  induction L using Multiset.induction_on
  · simp
  case cons x L ih =>
    rw [largest_cons,max_le_iff] at hl
    simp only [needs_cons,Nat.cast_add,sum_add_distrib]
    rw [mul_add,truncated_sum hl.1,ih hl.2,squares_cons,Multiset.sum_cons,Nat.cast_add]
    ring

theorem needs_chord (hr : largest R ≤ a) (hi : k ≤ a) :
    a * needs R k ≤ (a-k) * R.sum := by
  induction R using Multiset.induction_on
  · simp
  case cons x R ih =>
    rw [largest_cons,max_le_iff] at hr
    rw [needs_cons,Multiset.sum_cons,Nat.mul_add,Nat.mul_add]
    apply Nat.add_le_add _ (ih hr.2)
    by_cases h : k ≤ x
    · nlinarith [Nat.sub_add_cancel hi,Nat.sub_add_cancel h,hr.1]
    rw [Nat.sub_eq_zero_of_le (by omega),Nat.mul_zero]; exact Nat.zero_le _

theorem Stair.roof_pos (h : Stair a b w L R) (hi : 1 ≤ k) (hk : k ≤ a) :
    0 < roof b w R k := by
  have hh := needs_chord h.max hk
  rw [h.right] at hh
  have hc : (a:ℤ)*needs R k ≤ ((a:ℤ)-k)*b := by
    rw [← Nat.cast_sub hk]
    exact_mod_cast hh
  have ht : (b:ℤ) = w*(a:ℤ)+1 := by exact_mod_cast h.residue
  have hx : (k:ℤ) ≤ a*roof b w R k := by
    unfold roof
    linarith only [hc,congrArg (fun z : ℤ => k*z) ht]
  exact pos_of_mul_pos_right (lt_of_lt_of_le (by omega) hx) h.sides.apos.le

theorem Stair.start (h : Stair a b w L R) : roof b w R 0 = 0 := by
  rw [roof,needs_zero,h.right]
  ring

theorem Stair.finish (h : Stair a b w L R) : roof b w R a = 1 := by
  have he : (b:ℤ) = w*(a:ℤ)+1 := by exact_mod_cast h.residue
  rw [roof,needs_max h.max,he]
  ring

theorem Stair.area (h : Stair a b w L R) :
    2 * ∑ i ∈ Icc 1 a, roof b w R i = squares L + a := by
  have he : ∑ i ∈ Icc 1 a, roof b w R i = ∑ i ∈ range (a+1), roof b w R i := by
    apply sum_subset
    · intro i hi; rw [mem_Icc] at hi; rw [mem_range]; omega
    intro i hi hi'
    rw [mem_range] at hi
    rw [mem_Icc] at hi'
    rw [show i = 0 by omega,h.start]
  have hx := needs_sum (h.max.trans (Nat.le_succ _))
  rw [h.right] at hx
  have hr : (b:ℤ) = w*(a:ℤ)+1 := by exact_mod_cast h.residue
  have hl := linear_sum (a+1)
  rw [he]
  simp only [roof,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum,Nat.cast_add,Nat.cast_one]
  rw [Nat.cast_add,Nat.cast_one] at hl
  linarith only [h.energy,hx,hr,congrArg (fun z : ℤ => (w:ℤ)*z) hl,congrArg (fun z : ℤ => (a:ℤ)*z) hr]

theorem band_count {z : ℤ} (hz : 0 ≤ z) (hk : z ≤ (k:ℤ)) :
    (∑ j ∈ range k, if (j:ℤ) < z then (1:ℤ) else 0) = z := by
  rw [sum_boole]
  have he : (range k).filter (fun j : ℕ => (j:ℤ) < z) = range z.toNat := by
    ext j
    simp only [mem_filter,mem_range]
    omega
  rw [he,card_range,Int.toNat_of_nonneg hz]

theorem Stair.band_area (h : Stair a b w L R) (hk : b ≤ k) :
    ∑ j ∈ range k, ((band a b w R j).card:ℤ) = ∑ i ∈ Icc 1 a, roof b w R i := by
  simp only [band,← sum_boole]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [mem_Icc] at hi
  apply band_count (h.roof_pos hi.1 hi.2).le
  unfold roof
  have hh : (0:ℤ) ≤ w*i := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  omega

theorem Stair.equality (h : Stair a b w L R) (k : ℕ) :
    needs L k = (band a b w R k).card := by
  let N := a+b+k+1
  have ht : largest L ≤ N := by
    have := largest_le_sum L
    rw [h.left] at this
    unfold N
    omega
  have he := needs_sum ht
  rw [h.left,← h.area,← h.band_area (show b ≤ N by unfold N; omega)] at he
  have hh := (sum_eq_sum_iff_of_le (s := range N) (f := fun j => (needs L j:ℤ))
    (g := fun j => ((band a b w R j).card:ℤ))
    (fun j _ => by exact_mod_cast h.bound j)).mp (mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0) he)
  exact_mod_cast hh k (mem_range.mpr (by unfold N; omega))

end MirrorPeriods.Triangles.ZM
