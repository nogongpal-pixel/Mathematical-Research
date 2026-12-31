module

public import MirrorPeriods.Triangles.Obstruction

/-!
# Many admissible profiles for b = 2a + 1
-/

@[expose] public section
namespace MirrorPeriods.Triangles

open Multiset

variable {a h : ℕ}

def cost (L : Multiset ℕ) : ℕ := (L.map (fun i => i.choose 2)).sum


theorem cost_eq (L : Multiset ℕ) : squares L = (L.sum:ℤ) + 2 * cost L := by
  induction L using Multiset.induction_on with
  | empty => simp [cost]
  | cons i s ih =>
    rw [squares_cons,ih,sum_cons,Nat.cast_add]
    simp only [cost,map_cons,sum_cons,Nat.cast_add]
    linear_combination -(twice_choose ℤ i)

theorem cost_rep (m r : ℕ) : cost (replicate m r) = m * r.choose 2 := by
  simp [cost,smul_eq_mul]

theorem cost_add (S T : Multiset ℕ) : cost (S + T) = cost S + cost T := by
  simp [cost]

theorem choose_bound {i : ℕ} (hi : i ≤ h) : i.choose 2 ≤ h^2 := by
  rw [Nat.choose_two_right, sq]
  exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul hi ((Nat.sub_le _ _).trans hi))

abbrev Codes (h : ℕ) := ↥((Finset.Icc 3 h).powerset)

theorem code_bounds (s : Codes h) :
    s.val.val.sum ≤ h^2 ∧ cost s.val.val ≤ h*h^2 := by
  have hs := Finset.mem_powerset.mp s.property
  have hl : s.val.val.card ≤ h := by
    have := Finset.card_le_card hs
    rw [Nat.card_Icc] at this
    exact this.trans (by omega)
  have hi (i : ℕ) (hy : i ∈ s.val.val) : i ≤ h := (Finset.mem_Icc.mp (hs hy)).2
  constructor
  · refine (sum_le_card_nsmul _ h hi).trans ?_
    rw [smul_eq_mul,sq]
    exact Nat.mul_le_mul_right _ hl
  refine (sum_le_card_nsmul _ (h^2) ?_).trans ?_
  · intro i hj
    obtain ⟨j,hm,rfl⟩ := mem_map.mp hj
    exact choose_bound (hi _ hm)
  rw [card_map,smul_eq_mul]
  exact Nat.mul_le_mul_right _ hl

theorem big_choose (hh : 3 ≤ h) :
    12*h^2 ≤ 2*Nat.choose (4*h) 2 ∧ 2*Nat.choose (4*h) 2 ≤ 16*h^2 := by
  have he : 2 * Nat.choose (4*h) 2 = (4*h)*(4*h-1) := by
    obtain ⟨u,hu⟩ := Nat.even_mul_pred_self (4*h)
    rw [Nat.choose_two_right,hu]
    omega
  rw [he]
  constructor
  · nlinarith only [Nat.mul_le_mul_left (4*h) (show 3*h ≤ 4*h-1 by omega)]
  nlinarith only [Nat.mul_le_mul_left (4*h) (Nat.sub_le (4*h) 1)]

theorem fill_bounds (hh : 3 ≤ h) (ha : 64*h^2 ≤ a) (s : Codes h) :
    ∃ u v w : ℕ, s.val.val.sum + u*(4*h) + 2*v + w = a+h+1 ∧
      cost s.val.val + u*Nat.choose (4*h) 2 + v + (h+1).choose 2 = a*h := by
  obtain ⟨hs,hc⟩ := code_bounds s
  have hp := choose_bound (le_refl (h+1))
  have hx : cost s.val.val + (h+1).choose 2 ≤ a*h := by
    nlinarith [Nat.mul_le_mul_right h ha, Nat.mul_le_mul_right (h^2) hh]
  let d := a*h - (cost s.val.val + (h+1).choose 2)
  let c := Nat.choose (4*h) 2
  let u := d/c
  let v := d%c
  have hd : u*c+v = d := by rw [mul_comm]; exact Nat.div_add_mod d c
  have hv : v < c := Nat.mod_lt d (Nat.choose_pos (by omega))
  obtain ⟨hc₁,hc₂⟩ := big_choose hh
  change 12*h^2 ≤ 2*c at hc₁
  change 2*c ≤ 16*h^2 at hc₂
  have ht : u*c ≤ a*h := (Nat.le.intro hd).trans (Nat.sub_le _ _)
  have hu : 3 * (u*(4*h)) ≤ 2*a := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < h by omega)
    nlinarith only [Nat.mul_le_mul_left u hc₁,ht]
  refine ⟨u,v,a+h+1-(s.val.val.sum + u*(4*h) + 2*v),?_,?_⟩
  · omega
  change cost s.val.val + u*c + v + (h+1).choose 2 = a*h
  rw [add_assoc _ _ v,hd]
  unfold d
  omega

def filled (a h u v w : ℕ) (s : Codes h) : Multiset ℕ :=
  (a-h) ::ₘ (s.val.val + replicate u (4*h) + replicate v 2 + replicate w 1)

theorem filled_mem (hh : 3 ≤ h) (ha : 64*h^2 ≤ a) (s : Codes h)
    (u v w i : ℕ) (hi : i ∈ filled a h u v w s) :
    0 < i ∧ i ≤ a ∧ (i ∈ Finset.Icc 3 h → i ∈ s.val) := by
  have ht : 5*h ≤ a := by nlinarith
  have hs := Finset.mem_powerset.mp s.property
  simp only [filled,mem_cons,mem_add,mem_replicate,Finset.mem_val] at hi
  by_cases hn : i ∈ s.val
  · have := Finset.mem_Icc.mp (hs hn)
    exact ⟨by omega,by omega,fun _ => hn⟩
  rw [Finset.mem_Icc]
  simp only [hn,false_or] at hi
  exact ⟨by omega,by omega,fun h => False.elim (by omega)⟩

theorem filled_sum {u v w : ℕ} {s : Codes h} (ha : h ≤ a)
    (hs : s.val.val.sum + u*(4*h) + 2*v + w = a+h+1) :
    (filled a h u v w s).sum = 2*a+1 := by
  simp only [filled,sum_cons,sum_add,sum_replicate,smul_eq_mul,mul_one,mul_comm v 2]
  omega

theorem filled_energy {u v w : ℕ} {s : Codes h} (ha : h ≤ a)
    (hs : s.val.val.sum + u*(4*h) + 2*v + w = a+h+1)
    (hc : cost s.val.val + u*Nat.choose (4*h) 2 + v + (h+1).choose 2 = a*h) :
    (a:ℤ)^2 + squares (filled a h u v w s) = (a:ℤ)*(2*a+1)+1 := by
  rw [cost_eq,filled_sum ha hs]
  have hf : cost (filled a h u v w s) + (h+1).choose 2 = (a-h).choose 2 + a*h := by
    have hr (i : ℕ) (L : Multiset ℕ) : cost (i ::ₘ L) = i.choose 2 + cost L := by simp [cost]
    simp only [filled,hr,cost_add,cost_rep,show Nat.choose 1 2 = 0 by decide,
      show Nat.choose 2 2 = 1 by decide,mul_one,mul_zero,add_zero]
    omega
  have he := congrArg (Nat.cast : ℕ → ℤ) hf
  have hv := twice_choose ℤ (a-h)
  have hw := twice_choose ℤ (h+1)
  simp only [Nat.cast_sub ha,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] at he hv hw ⊢
  linear_combination 2*he + hv - hw

theorem encode (hh : 3 ≤ h) (ha : 64*h^2 ≤ a) (s : Codes h) :
    ∃ z : Full a (2*a+1), ∀ i ∈ Finset.Icc 3 h, i ∈ z.val.val.2.parts ↔ i ∈ s.val := by
  obtain ⟨u,v,w,hs,hc⟩ := fill_bounds hh ha s
  have hb : h ≤ a := by nlinarith
  have hp : 0 < a := by omega
  let q : Nat.Partition (2*a+1) :=
    ⟨filled a h u v w s,fun {i} hi => (filled_mem hh ha s u v w i hi).1,filled_sum hb hs⟩
  have hq : largest q.parts ≤ a := largest_le.mpr fun i hi =>
    (filled_mem hh ha s u v w i hi).2.1
  have hz : Admissible (onePart a hp) q := by
    constructor <;> try simp only [onePart,largest_singleton,squares_singleton,Nat.cast_add,
      Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
    · exact filled_energy hb hs hc
    all_goals omega
  refine ⟨⟨⟨⟨_,_⟩,hz⟩,rfl⟩,?_⟩
  intro i hi
  constructor
  · exact fun hx => (filled_mem hh ha s u v w i hx).2.2 hi
  intro hn
  exact mem_cons_of_mem (mem_add.mpr (Or.inl (mem_add.mpr (Or.inl (mem_add.mpr (Or.inl hn))))))

/-- Exponentially many profiles with singleton first partition, for a coprime family. -/
theorem exponential_lower (hh : 3 ≤ h) (ha : 64*h^2 ≤ a) :
    2^(h-2) ≤ fullCount a (2*a+1) := by
  classical
  let g := fun s : Codes h => (encode hh ha s).choose
  have hg : Function.Injective g := by
    intro s t he
    apply Subtype.ext
    ext i
    by_cases hi : i ∈ Finset.Icc 3 h
    · have hs : i ∈ (g s).val.val.2.parts ↔ i ∈ s.val := (encode hh ha s).choose_spec i hi
      rw [he] at hs
      exact hs.symm.trans ((encode hh ha t).choose_spec i hi)
    exact iff_of_false (fun h => hi (Finset.mem_powerset.mp s.property h))
      (fun h => hi (Finset.mem_powerset.mp t.property h))
  have hc := Fintype.card_le_of_injective g hg
  rw [Fintype.card_coe,Finset.card_powerset,Nat.card_Icc,show h+1-3 = h-2 by omega] at hc
  exact hc

end MirrorPeriods.Triangles
