import WeightedChain

/-! Conditional means of integer observations on finite prefix fibres.
A common scale is the product of all positive prefix masses. Reversing
the two sums in each fibre proves exact centering against predictable
tests, even when the original law has unequal integer weights. -/

namespace QueensAzuma
open QueensChain QueensGrowth

variable {α β : Type}

def isum (ps : List α) (g : α → Int) : Int := (ps.map g).sum
theorem isum_congr {ps : List α} {f g : α → Int} (h : ∀ p ∈ ps, f p = g p) :
    isum ps f = isum ps g := congrArg List.sum (List.map_congr_left h)
theorem isum_le {ps : List α} {f g : α → Int} (h : ∀ p ∈ ps, f p ≤ g p) :
    isum ps f ≤ isum ps g := by
  induction ps with
  | nil => exact Int.le_refl _
  | cons p ps ih =>
    obtain ⟨hp,hs⟩ := List.forall_mem_cons.mp h
    exact Int.add_le_add hp (ih hs)

theorem isum_add (ps : List α) (f g : α → Int) :
    isum ps (fun p => f p + g p) = isum ps f + isum ps g := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [isum,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem isum_sub (ps : List α) (f g : α → Int) :
    isum ps (fun p => f p - g p) = isum ps f - isum ps g := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [isum,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem isum_mul (ps : List α) (f : α → Int) (a : Int) :
    isum ps (fun p => f p * a) = isum ps f * a := by
  induction ps with
  | nil => simp [isum]
  | cons p ps ih =>
    simp only [isum,List.map_cons,List.sum_cons,Int.add_mul] at ih ⊢
    rw [ih]

theorem isum_cast (ps : List α) (f : α → Nat) :
    isum ps (fun p => (f p : Int)) = (total ps f : Int) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [isum,List.map_cons,List.sum_cons,total_cons,Int.ofNat_add] at ih ⊢
    rw [ih]

theorem isum_swap (ps : List α) (qs : List β) (f : α → β → Int) :
    isum ps (fun p => isum qs (f p)) = isum qs (fun q => isum ps (fun p => f p q)) := by
  induction ps with
  | nil =>
    change 0 = isum qs (fun _ => 0)
    induction qs with
    | nil => rfl
    | cons q qs ih => simp only [isum,List.map_cons,List.sum_cons,Int.zero_add] at ih ⊢; exact ih
  | cons p ps ih =>
    change isum qs (f p) + isum ps (fun p => isum qs (f p)) =
      isum qs (fun q => f p q + isum ps (fun p => f p q))
    rw [ih,isum_add]

variable [DecidableEq α] {ps : List (List α)} {w : List α → Nat} {n i D : Nat}

def denominator (ps : List (List α)) (w : List α → Nat) (n : Nat) :=
  mult (List.range n) (fun i => mult ps (prefixMass ps w i))

theorem denominator_pos (pos : ∀ p ∈ ps, 0 < w p) (n : Nat) :
    0 < denominator ps w n :=
  mult_pos (fun i _ => mult_pos (prefix_positive pos i))

theorem prefix_dvd (w : List α → Nat) (hi : i < n) {p : List α} (hp : p ∈ ps) :
    prefixMass ps w i p ∣ denominator ps w n := by
  have u : prefixMass ps w i p ∣ mult ps (prefixMass ps w i) :=
    divides_prod (List.mem_map_of_mem hp)
  exact Nat.dvd_trans u (divides_prod (List.mem_map_of_mem (List.mem_range.mpr hi)))

def kernel (w : List α → Nat) (i : Nat) (p q : List α) : Nat :=
  if q.take i = p.take i then w q else 0

def numerator (ps : List (List α)) (w : List α → Nat) (i : Nat) (d : List α → Int) (p : List α) :=
  isum ps fun q => (kernel w i p q : Int) * d q

def prediction (ps : List (List α)) (w : List α → Nat) (i D : Nat) (d : List α → Int)
    (p : List α) : Int :=
  numerator ps w i d p * ((D / prefixMass ps w i p : Nat) : Int)

theorem same_prediction {p q : List α} (eq : p.take i = q.take i) (d : List α → Int) :
    prediction ps w i D d p = prediction ps w i D d q := by
  simp only [prediction,numerator,kernel,prefixMass,eq]

theorem cast_kernel (ps : List (List α)) (w : List α → Nat) (i : Nat) (p : List α) :
    isum ps (fun q => (kernel w i p q : Int)) = (prefixMass ps w i p : Int) :=
  isum_cast ps (kernel w i p)

theorem prediction_bound (divide : ∀ p ∈ ps, prefixMass ps w i p ∣ D) {B : Nat}
    {d : List α → Int} (jump : ∀ p ∈ ps, (d p).natAbs ≤ B) {p : List α} (hp : p ∈ ps) :
    (prediction ps w i D d p).natAbs ≤ D*B := by
  have bnd (q : List α) (hq : q ∈ ps) : -(B:Int) ≤ d q ∧ d q ≤ (B:Int) := by
    have := jump q hq; omega
  have up : numerator ps w i d p ≤ (prefixMass ps w i p : Int) * B := by
    rw [← cast_kernel,← isum_mul]
    exact isum_le fun q hq => Int.mul_le_mul_of_nonneg_left (bnd q hq).2 (by omega)
  have lo : (prefixMass ps w i p : Int) * -(B:Int) ≤ numerator ps w i d p := by
    rw [← cast_kernel,← isum_mul]
    exact isum_le fun q hq => Int.mul_le_mul_of_nonneg_left (bnd q hq).1 (by omega)
  rw [Int.mul_neg] at lo
  have z : (numerator ps w i d p).natAbs ≤ prefixMass ps w i p * B := by omega
  rw [prediction, Int.natAbs_mul, Int.natAbs_ofNat]
  refine Nat.le_trans (Nat.mul_le_mul_right _ z) ?_
  rw [Nat.mul_right_comm,Nat.mul_div_cancel' (divide _ hp)]
  exact Nat.le_refl _

theorem predictive_test (divide : ∀ p ∈ ps, prefixMass ps w i p ∣ D)
    (d : List α → Int) (g : List α → Nat)
    (prior : ∀ p ∈ ps, ∀ q ∈ ps, p.take i = q.take i → g p = g q) :
    isum ps (fun p => ((w p * g p : Nat) : Int) * ((D:Int) * d p - prediction ps w i D d p)) = 0 := by
  let F := fun p q => ((kernel w i p q:Int) * d q) *
    ((D / prefixMass ps w i p : Nat) : Int) * ((w p * g p : Nat) : Int)
  have left (p : List α) : ((w p * g p : Nat) : Int) * prediction ps w i D d p = isum ps (F p) := by
    unfold F prediction numerator
    rw [isum_mul,isum_mul,Int.mul_comm]
  have right (q : List α) (hq : q ∈ ps) :
      isum ps (fun p => F p q) = ((w q * g q : Nat) : Int) * ((D:Int)*d q) := by
    let A := ((w q:Int) * d q) * ((D / prefixMass ps w i q : Nat) : Int) * (g q:Int)
    calc
      _ = isum ps (fun p => (kernel w i q p:Int) * A) := by
        apply isum_congr
        intro p hp
        by_cases same : p.take i = q.take i
        · have gm := prior p hp q hq same
          simp only [F,A,kernel,prefixMass,same,gm,if_pos rfl,if_true,Int.ofNat_mul]
          ac_rfl
        simp [F,kernel,same,Ne.symm same]
      _ = (prefixMass ps w i q : Int) * A := by rw [isum_mul,cast_kernel]
      _ = (((prefixMass ps w i q * (D / prefixMass ps w i q) : Nat):Int)) *
          ((w q:Int) * (g q:Int) * d q) := by
        unfold A
        rw [Int.ofNat_mul]
        ac_rfl
      _ = _ := by rw [Nat.mul_div_cancel' (divide q hq),Int.ofNat_mul]; ac_rfl
  simp only [Int.mul_sub,isum_sub,left]
  rw [isum_swap ps ps F,isum_congr right,Int.sub_self]

end QueensAzuma
