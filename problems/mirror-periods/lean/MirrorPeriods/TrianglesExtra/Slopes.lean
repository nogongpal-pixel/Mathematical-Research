module

public import MirrorPeriods.TrianglesExtra.Tall

/-!
# Integer concavity on an interval
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Triangles.ZM

def rev (a : ℕ) (T : ℕ → ℤ) (i : ℕ) := T (a-i)

structure Hill (a c : ℕ) (T : ℕ → ℤ) : Prop where
  shape : Concave a T
  within : c ≤ a
  peak : T c = a
  bounds : ∀ i, i ≤ a → 0 ≤ T i ∧ T i ≤ a
  inj : ∀ i, i ≤ a → ∀ j, j ≤ a → T i = T j → i = j
  onto : ∀ x : ℤ, 0 ≤ x → x ≤ a → ∃ i ≤ a, T i = x

variable {T : ℕ → ℤ} {a b c i j k l r x y w : ℕ} {L R : Multiset ℕ}
theorem rev_rev (T : ℕ → ℤ) (hi : i ≤ a) : rev a T (a-i) = T i := by
  rw [rev,Nat.sub_sub_self hi]

theorem Concave.reverse (h : Concave a T) : Concave a (rev a T) := by
  intro i j hij hj
  have hx := h (i:=a-(j+1)) (j:=a-(i+1)) (by omega) (by omega)
  rw [show a-(j+1)+1 = a-j by omega,show a-(i+1)+1 = a-i by omega] at hx
  unfold rev
  omega

theorem Hill.reverse (h : Hill a c T) : Hill a (a-c) (rev a T) := by
  refine ⟨h.shape.reverse,Nat.sub_le _ _,(rev_rev T h.within).trans h.peak,
    fun i _ => h.bounds _ (Nat.sub_le _ _),?_,?_⟩
  · intro i hi j hj he
    have := h.inj _ (Nat.sub_le a i) _ (Nat.sub_le a j) he
    omega
  intro x hx hy
  obtain ⟨i,hi,he⟩ := h.onto _ hx hy
  exact ⟨_,Nat.sub_le a i,(rev_rev T hi).trans he⟩

theorem gain_le {z : ℤ} (hi : i ≤ j) (h : ∀ r, i ≤ r → r < j → T (r+1) - T r ≤ z) :
    T j - T i ≤ (j-i:ℤ)*z := by
  induction j, hi using Nat.le_induction
  · simp
  case succ j hj ih =>
    have := ih (fun r hr ht => h r hr (by omega))
    rw [Nat.cast_succ]
    linarith only [this,h j hj (by omega)]

theorem le_gain {z : ℤ} (hi : i ≤ j) (h : ∀ r, i ≤ r → r < j → z ≤ T (r+1) - T r) :
    (j-i:ℤ)*z ≤ T j - T i := by
  induction j, hi using Nat.le_induction
  · simp
  case succ j hj ih =>
    have := ih (fun r hr ht => h r hr (by omega))
    rw [Nat.cast_succ]
    linarith only [this,h j hj (by omega)]

theorem Concave.after (h : Concave a T) (hi : i ≤ j) (hj : j ≤ a) (he : T (i+1) ≤ T i) :
    T j ≤ T i := by
  have hh (r : ℕ) (hr : i ≤ r) (ht : r < j) : T (r+1) - T r ≤ 0 := by
    have := h hr (ht.trans_le hj)
    omega
  have := gain_le hi hh
  omega

theorem Concave.rise (h : Concave a T) (hi : i ≤ j) (hj : j ≤ a) (he : T i < T j) :
    T i < T (i+1) := by
  by_contra! h'
  exact he.not_ge (h.after hi hj h')

theorem Hill.slope (h : Hill a c T) (hi : i < c) : 1 ≤ T (i+1) - T i := by
  have hc := h.within
  have hm := h.bounds i (by omega)
  have hl : T i ≠ T c := fun he => hi.ne (h.inj _ (by omega) _ hc he)
  have := h.shape.rise hi.le hc (by have := h.peak; omega)
  omega

theorem Hill.up (h : Hill a c T) (hi : i ≤ j) (hj : j ≤ c) :
    (j:ℤ)-i ≤ T j - T i := by
  simpa only [mul_one] using le_gain hi (fun r _ hr => h.slope (hr.trans_le hj))

theorem Hill.down (h : Hill a c T) (hc : c ≤ i) (hi : i ≤ j) (hj : j ≤ a) :
    (j:ℤ)-i ≤ T i - T j := by
  have hh := h.reverse.up (i:=a-j) (j:=a-i) (by omega) (by omega)
  rw [rev_rev T hj,rev_rev T (by omega)] at hh
  omega

theorem Hill.missing (h : Hill a c T) (hi : i < c) (hk : T i < T k) (hl : T k < T (i+1)) :
    c < k := by
  by_contra! hle
  by_cases he : k ≤ i
  · have := h.up he hi.le
    omega
  have := h.up (i:=i+1) (by omega) hle
  omega

theorem Hill.filled (h : Hill a c T) (he : T (i+1) = T i + 1)
    (hj : i ≤ j) (hc : j ≤ c) : T j = T i + ((j:ℤ)-i) := by
  have hd (r : ℕ) (hr : i ≤ r) (ht : r < j) : T (r+1) - T r ≤ 1 := by
    have := h.shape hr (ht.trans_le (hc.trans h.within))
    omega
  have hu := gain_le hj hd
  have := h.up hj hc
  omega

theorem Hill.consecutive (h : Hill a c T) (hi : i < j) (hj : j ≤ c)
    (he : T j = T i + 1) (hk : c < k) (ha : k ≤ a) : T k < T i := by
  have hu := h.up hi.le hj
  have hs : T (i+1) = T i + 1 := by rw [show i+1 = j by omega,he]
  by_contra! hle
  have hc := hi.trans_le hj
  have hw := h.filled hs hc.le le_rfl
  have ht := (h.bounds k ha).2
  have hp := h.peak
  let r := i + (T k - T i).toNat
  have hr : r ≤ c := by unfold r; omega
  have hf := h.filled hs (show i ≤ r by unfold r; omega) hr
  have hx : T r = T k := by unfold r at *; omega
  have := h.inj r (hr.trans h.within) k ha hx
  omega

theorem Hill.skipped (h : Hill a c T) (hi : i < c) {x : ℤ}
    (hx : T i < x) (hy : x < T (i+1)) : ∃ k, c < k ∧ k ≤ a ∧ T k = x := by
  have hc := h.within
  have h₁ := (h.bounds i (by omega)).1
  have h₂ := (h.bounds (i+1) (by omega)).2
  obtain ⟨k,hk,rfl⟩ := h.onto x (by omega) (by omega)
  exact ⟨k,h.missing hi hx hy,hk,rfl⟩

theorem Hill.small (h : Hill a c T) (hi : i+1 < c) : T (i+1) - T i ≤ 2 := by
  by_contra! hh
  obtain ⟨j,hj,hja,hjt⟩ := h.skipped (i:=i) (x:=T i+1) (by omega) (by omega) (by omega)
  obtain ⟨k,hk,hka,hkt⟩ := h.skipped (i:=i) (x:=T i+2) (by omega) (by omega) (by omega)
  have hk' : k < j := by
    by_contra! he
    have := h.down hj.le he hka
    omega
  have ht : rev a T (a-k) = rev a T (a-j) + 1 := by
    rw [rev_rev T hka,rev_rev T hja]
    omega
  have ha := h.within
  have := h.reverse.consecutive (by omega) (by omega) ht (k:=a-(i+1)) (by omega) (by omega)
  rw [rev_rev T (by omega),rev_rev T hja] at this
  omega

theorem Hill.last (h : Hill a c T) (hc : 2 ≤ c) : (a:ℤ)-2 ≤ T (c-1) := by
  have hh := h.small (i:=c-2) (by omega)
  have hl := h.within
  have hd := h.shape (i:=c-2) (j:=c-1) (by omega) (by omega)
  rw [show c-1+1=c by omega,h.peak] at hd
  omega

theorem Hill.middle (h : Hill a c T) (hi : i+1 < c) (hc : c+2 ≤ a) : T (i+1) = T i + 2 := by
  have ht := h.slope (i:=i) (by omega)
  have hs := h.small hi
  by_contra! he
  have hx := h.consecutive (i:=i) (j:=i+1) (by omega) hi.le (by omega) (k:=c+1) (by omega) (by omega)
  have hv := h.up (i:=i) (show i ≤ c by omega) (le_refl c)
  rw [h.peak] at hv
  have hd := h.reverse.last (by omega)
  rw [show a-c-1=a-(c+1) by omega,rev_rev T (by omega)] at hd
  omega

theorem Hill.twice (h : Hill a c T) (hi : i < c) (hc : c+2 ≤ a) : T i = T 0 + 2*i := by
  induction i
  · simp
  case succ i ih =>
    rw [h.middle hi hc,ih (by omega)]
    omega

theorem Hill.zigzag (h : Hill a c T) (hc : 2 ≤ c) (hd : c+2 ≤ a) (h₀ : T 0 = 0) (h₁ : T a = 1)
    (hi : i ≤ a) : T i = min (2*(i:ℤ)) (2*((a:ℤ)-i)+1) := by
  have hv : rev a T 0 = 1 := by rw [rev,Nat.sub_zero,h₁]
  rcases lt_trichotomy i c with hlt|rfl|hgt
  · have := h.twice hlt hd
    have := h.up hlt.le (le_refl c)
    have := h.peak
    omega
  · have hL := h.last hc
    rw [h.twice (by omega) hd] at hL
    have hR := h.reverse.last (by omega)
    rw [h.reverse.twice (by omega) (by omega)] at hR
    rw [h.peak]
    omega
  have ht := h.reverse.twice (i:=a-i) (by omega) (by omega)
  rw [rev_rev T hi] at ht
  have := h.down (le_refl c) hgt.le hi
  have := h.peak
  omega

end MirrorPeriods.Triangles.ZM
