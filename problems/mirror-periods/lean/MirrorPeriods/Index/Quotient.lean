module

public import MirrorPeriods.Index.Word

/-!
# The two formulas (7.1), (7.2) and division before reduction
-/

@[expose] public section
namespace MirrorPeriods.Index

/-- The integer constants in the odd and even rows of (7.1), (7.2). -/
structure Row where
  start : ℕ
  den : ℤ
  mult : ℤ
  delta : ℤ

def odd : Row := ⟨1,2,1,1⟩
def even : Row := ⟨2,3,8,4⟩

def row (n : ℕ) := if n%2 = 1 then odd else even
def count (n : ℕ) := n/2 + 1 - (row n).start

def Row.E (r : Row) (v : State) := (r.mult * v.P + 1) / r.den
def Row.b (r : Row) (v : State) := r.E v + r.delta*v.t
def Row.m (r : Row) (v : State) := r.den * r.b v * v.g - r.den + 1

def exponents (n : ℕ) := word (row n).start (count n)
def E (n : ℕ) := (row n).E (readWord (exponents n))
def bPrime (n : ℕ) := (row n).b (readWord (exponents n))
def mPrime (n : ℕ) := (row n).m (readWord (exponents n))

def defect (n : ℕ) := Int.gcd (mPrime n) (E n)
def Conjecture74 : Prop := ∀ n : ℕ, 2 ≤ n → defect n = 1

variable {a b c p : ℤ} {u v : State} {r : Row}

theorem div_mod (hc : c ≠ 0) (h : a ≡ b [ZMOD c*p]) : a/c ≡ b/c [ZMOD p] := by
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp h
  rw [show b = a+c*(p*t) by rw [← mul_assoc, ← ht, add_sub_cancel],
    Int.add_mul_ediv_left _ _ hc]
  simp [Int.modEq_iff_dvd]

theorem row_den (n : ℕ) : (row n).den ≠ 0 := by
  by_cases h : n%2 = 1 <;> simp [row, h, odd, even]

theorem Congr.E (hr : r.den ≠ 0) (h : Congr (r.den*p) u v) :
    r.E u ≡ r.E v [ZMOD p] := by
  exact div_mod hr ((h.prod.mul_left _).add_right _)

theorem Congr.m (hr : r.den ≠ 0) (h : Congr (r.den*p) u v) :
    r.m u ≡ r.m v [ZMOD p] := by
  have hb : r.b u ≡ r.b v [ZMOD p] :=
    (h.E hr).add ((h.front.of_dvd (dvd_mul_left _ _)).mul_left r.delta)
  exact (((hb.mul_left r.den).mul (h.back.of_dvd (dvd_mul_left _ _))).sub_right _).add_right 1

theorem test {d n : ℕ} (hw : machine ((row n).den * d) (row n).start (count n) = v)
    (hm : (row n).m v ≡ 0 [ZMOD d]) (he : (row n).E v ≡ 0 [ZMOD d]) :
    d ∣ defect n := by
  have h := machine_correct ((row n).den*d) (row n).start (count n)
  rw [hw, ← read_word] at h
  exact Int.dvd_gcd (Int.modEq_zero_iff_dvd.mp ((h.m (row_den n)).trans hm))
    (Int.modEq_zero_iff_dvd.mp ((h.E (row_den n)).trans he))

end MirrorPeriods.Index
