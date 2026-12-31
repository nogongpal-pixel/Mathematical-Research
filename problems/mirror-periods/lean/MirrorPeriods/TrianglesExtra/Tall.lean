module

public import MirrorPeriods.TrianglesExtra.Roof

/-!
# First differences of the degree histogram and of the roof
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Triangles.ZM

def tall (L : Multiset ℕ) (k : ℕ) := (L.filter (k < ·)).card

def hits (a : ℕ) (T : ℕ → ℤ) (k : ℕ) :=
  (Icc 1 a).filter (fun i => T i = (k:ℤ)+1)

def Concave (a : ℕ) (T : ℕ → ℤ) : Prop :=
  ∀ ⦃i j : ℕ⦄, i ≤ j → j < a → T (j+1) - T j ≤ T (i+1) - T i

variable {n m u v : V} {f g h : LP} {a b k l x y : ℕ} {L R : Multiset ℕ} {c p : ℤ}
variable {i j d : ℤ} {r w : ℕ}
@[simp] theorem tall_zero (k : ℕ) : tall 0 k = 0 := by
  simp [tall]

theorem tall_cons (x k : ℕ) (L : Multiset ℕ) :
    tall (x ::ₘ L) k = tall L k + if k < x then 1 else 0 := by
  unfold tall
  rw [Multiset.filter_cons,Multiset.card_add,add_comm]
  split <;> simp

theorem tall_card (h : Positive L) : tall L 0 = L.card := by
  induction L using Multiset.induction_on
  · simp
  case cons x L ih =>
    rw [tall_cons,ite_eq_left (h x (Multiset.mem_cons_self ..)),ih h.tail,Multiset.card_cons]

theorem needs_succ (L : Multiset ℕ) (k : ℕ) : needs L k = needs L (k+1) + tall L k := by
  induction L using Multiset.induction_on
  · simp
  case cons x L ih =>
    rw [needs_cons,needs_cons,tall_cons,ih]
    split <;> omega

theorem tall_succ (L : Multiset ℕ) (k : ℕ) : tall L k = tall L (k+1) + L.count (k+1) := by
  induction L using Multiset.induction_on
  · simp
  case cons x L ih =>
    rw [tall_cons,tall_cons,Multiset.count_cons,ih]
    split_ifs <;> omega

theorem tall_antitone (L : Multiset ℕ) : Antitone (tall L) := by
  apply antitone_nat_of_succ_le
  intro k
  have := tall_succ L k
  omega

theorem tall_eq_zero (h : largest L ≤ k) : tall L k = 0 := by
  have := needs_succ L k
  rw [needs_max h] at this
  omega

theorem tall_inj (hl : Positive L) (hr : Positive R) (he : ∀ k, tall L k = tall R k) : L = R := by
  apply Multiset.ext.mpr
  rintro (_|k)
  · rw [Multiset.count_eq_zero_of_notMem (fun h => lt_irrefl 0 (hl _ h)),
      Multiset.count_eq_zero_of_notMem (fun h => lt_irrefl 0 (hr _ h))]
  have := tall_succ L k
  rw [he,he] at this
  exact Nat.add_left_cancel (this.symm.trans (tall_succ R k))

theorem mem_hits {T : ℕ → ℤ} {i : ℕ} :
    i ∈ hits a T k ↔ (1 ≤ i ∧ i ≤ a) ∧ T i = (k:ℤ)+1 := by
  simp only [hits,mem_filter,mem_Icc]

theorem Stair.freq (h : Stair a b w L R) (k : ℕ) :
    (hits a (roof b w R) k).card = tall L k := by
  have he : band a b w R k = band a b w R (k+1) ∪ hits a (roof b w R) k := by
    ext i
    simp only [band,mem_hits,mem_union,mem_filter,mem_Icc,Nat.cast_add,Nat.cast_one]
    omega
  have hd : Disjoint (band a b w R (k+1)) (hits a (roof b w R) k) := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    rw [mem_hits] at hi'
    rw [band,mem_filter] at hi
    omega
  have hx := needs_succ L k
  rw [h.equality,h.equality,he,card_union_of_disjoint hd] at hx
  exact Nat.add_left_cancel hx

theorem roof_diff (b w i : ℕ) (R : Multiset ℕ) :
    roof b w R (i+1) - roof b w R i = (tall R i : ℤ) - w := by
  unfold roof
  rw [needs_succ R i, Nat.cast_add,Nat.cast_one, Nat.cast_add]
  ring

theorem roof_concave (a b w : ℕ) (R : Multiset ℕ) : Concave a (roof b w R) := by
  intro i j h _
  rw [roof_diff,roof_diff]
  have := tall_antitone R h
  omega

theorem Stair.near (h : Stair a b w L R) : roof b w R 1 = (R.card:ℤ)-w := by
  simpa only [h.start,sub_zero,tall_card h.rp] using roof_diff b w 0 R

theorem Stair.far (h : Stair a b w L R) (hc : largest R < a) :
    roof b w R (a-1) = (w:ℤ)+1 := by
  have he := roof_diff b w (a-1) R
  rw [Nat.sub_add_cancel (by omega),h.finish,tall_eq_zero (by omega)] at he
  omega

theorem Stair.core_unique {b' w' : ℕ} {L' R' : Multiset ℕ} (h : Stair a b w L R)
    (h' : Stair a b' w' L' R') (hc : largest R < a) (hc' : largest R' < a)
    (he : ∀ i ≤ a, roof b w R i = roof b' w' R' i) :
    w = w' ∧ b = b' ∧ L = L' ∧ R = R' := by
  have hf := he (a-1) (Nat.sub_le _ _)
  rw [h.far hc,h'.far hc'] at hf
  have hw : w = w' := by omega
  refine ⟨hw,by rw [h.residue,h'.residue,hw],tall_inj h.lp h'.lp ?_,tall_inj h.rp h'.rp ?_⟩
  · intro k
    rw [← h.freq,← h'.freq]
    congr 1
    ext i
    rw [mem_hits,mem_hits]
    by_cases ha : i ≤ a
    · rw [he i ha]
    simp [ha]
  intro i
  by_cases hi : i < a
  · have hd := roof_diff b w i R
    rw [he _ hi,he _ hi.le,roof_diff] at hd
    omega
  rw [tall_eq_zero (by omega),tall_eq_zero (by omega)]

end MirrorPeriods.Triangles.ZM
