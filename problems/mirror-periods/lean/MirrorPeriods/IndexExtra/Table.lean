module

public import MirrorPeriods.IndexExtra.ReflexiveIndex
public import MirrorPeriods.Index.Charges

/-!
# Exact residues and index inequalities for all four table rows
-/

@[expose] public section
namespace MirrorPeriods.Index

variable {n p k : ℕ} {v : State} {b : ℤ}

structure ResidueRow (n p k : ℕ) (v : State) (b : ℤ) : Prop where
  steps : count n = k
  state : reduce ((row n).den * p) (readWord (exponents n)) = v
  E_residue : E n % p = 0
  b_residue : bPrime n % p = b
  m_residue : mPrime n % p = 0
  divisor : p ∣ defect n
  loss : (p : ℤ) * reflexiveIndex n ≤ mPrime n
  strict : (reflexiveIndex n : ℤ) < mPrime n

theorem congr_reduce_eq {d : ℤ} {u v : State} (h : Congr d u v) :
    reduce d u = reduce d v := by
  unfold reduce
  exact congr (congrArg₂ State.mk h.prod h.front) h.back

theorem certify_row (hn : 2 ≤ n) (hp : 1 < p) (hk : count n = k)
    (hw : machine ((row n).den * p) (row n).start (count n) = v)
    (hv : reduce ((row n).den * p) v = v)
    (he : (row n).E v % p = 0) (hb : (row n).b v % p = b)
    (hm : (row n).m v % p = 0) :
    ResidueRow n p k v b := by
  have h := machine_correct ((row n).den * p) (row n).start (count n)
  rw [hw, ← read_word] at h
  have hb' : bPrime n ≡ (row n).b v [ZMOD p] :=
    (h.E (row_den n)).add ((h.front.of_dvd (dvd_mul_left _ _)).mul_left (row n).delta)
  have hd : p ∣ defect n := test hw (he := by simpa only [Int.ModEq,Int.zero_emod] using he)
    (by simpa only [Int.ModEq,Int.zero_emod] using hm)
  obtain ⟨hm',hl⟩ := loss hn hp hd
  rw [← reflexive_index hn] at hm' hl
  exact ⟨hk,(congr_reduce_eq h).trans hv,Eq.trans (h.E (row_den n)) he, Eq.trans hb' hb,
    Eq.trans (h.m (row_den n)) hm,hd,hl,hm'⟩

theorem table_159 : ResidueRow 159 53 79 ⟨105,87,99⟩ 34 :=
  certify_row (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)

theorem table_254 : ResidueRow 254 499 126 ⟨187,1252,37⟩ 18 :=
  certify_row (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)

theorem table_764 : ResidueRow 764 151 381 ⟨283,61,361⟩ 93 :=
  certify_row (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)

theorem table_892 : ResidueRow 892 523 445 ⟨196,235,1444⟩ 417 :=
  certify_row (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)

theorem first_orders :
    mPrime 2 = 19 ∧ mPrime 3 = 493 ∧ mPrime 4 = 1201495 ∧
    E 2 = 3 ∧ E 3 = 8 ∧ E 4 = 691 := by
  decide +kernel

end MirrorPeriods.Index
