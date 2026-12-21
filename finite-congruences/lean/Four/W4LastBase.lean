import Four.W4Words
import Four.W4Low
import Four.W4Star

/-! # The last transformed term, split by depth
We first separate the phases in the first and the last letters.
This leaves only four values to evaluate for each phase. -/
noncomputable section
namespace Four.WeightFour.Last
open Finset
variable {K : Type*} [Field K] {i ζ : K}

theorem phase (hi : i^2 = -1) (x : ZMod 4) :
    i^x.val = if x.val = 0 then 1 else if x.val = 1 then i else
      if x.val = 2 then -1 else -i := by
  have h := ZMod.val_lt x
  rcases (show x.val=0 ∨ x.val=1 ∨ x.val=2 ∨ x.val=3 by omega) with h|h|h|h <;>
    rw [h] <;> norm_num [hi,show i^3 = -i by rw [pow_succ,hi,neg_mul,one_mul]]

private lemma phase_add (hi : i^2 = -1) (a b : ZMod 4) :
    i^(a+b).val = i^a.val * i^b.val := by
  have h4 : i^4 = 1 := by rw [show 4=2*2 by decide, pow_mul,hi]; norm_num
  rw [ZMod.val_add, ← pow_add]
  conv_rhs => rw [← Nat.mod_add_div (a.val+b.val) 4, pow_add, pow_mul, h4, one_pow, mul_one]

def first (i : K) (e a : ℕ) := i^((e:ZMod 4)*(0-a)).val
def middle (i : K) (a b : ℕ) := i^((2:ZMod 4)*(a-b)).val
def outer (i : K) (v b c : ℕ) :=
  i^((v:ZMod 4)*c).val - i^((2:ZMod 4)*(b-c) + v*c).val

variable {p : ℕ} [Fact p.Prime]

theorem root2 (hp : 5 < p) (hi : i^2 = -1)
    (hζ : ∀ n : ℕ, ζ^n = i^(rho p n).val) : ζ^2 = -1 := by
  obtain ⟨y,hy,_,h⟩ := roots hp i hi
  rw [← pow_one ζ,hζ,← h,pow_one,hy]

theorem root3 (hp : 5 < p) (hi : i^2 = -1)
    (hζ : ∀ n : ℕ, ζ^n = i^(rho p n).val) : ζ^3 = -ζ := by
  rw [pow_succ, root2 hp hi hζ, neg_one_mul]

variable [Algebra (ZMod p) K]

def pair (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] (i : K) (v : ℕ) (u : ℕ → K) :=
  ∑ a ∈ range 4, ∑ b ∈ range 4, u a * outer i v a b * algebraMap (ZMod p) K (H2 p 3 1 a b)

def triple (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] (i : K) (v : ℕ) (u : ℕ → K) :=
  ∑ a ∈ range 4, ∑ b ∈ range 4, ∑ c ∈ range 4,
    u a * middle i a b * outer i v b c * algebraMap (ZMod p) K (H3 p 1 2 1 a b c)

theorem term_pair (hp : 5 < p) (hi : i^2 = -1) (hζ : ∀ n : ℕ, ζ^n = i^(rho p n).val)
    (e v : ℕ) :
    pt p (jj (kk (kk (op (ζ^e) seed)))) (ζ^v) = pair p i v (first i e) := by
  have h := word2 hi hζ 3 1 e 0 v
  have h' := word2 hi hζ 3 1 e 2 v
  have hb (z : K) : block 3 z seed = kk (kk (op z seed)) := by
    rw [block_succ 2, block_succ 1, block_one]
  simp only [hb, block_one, pow_zero, root2 hp hi hζ] at h h'
  rw [jj, pt_sub, h, h', pair, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  simp only [first, outer, Nat.cast_zero, Nat.cast_ofNat, zero_mul, add_zero, ← sub_mul]
  rw [mul_sub (i^_), ← phase_add hi, ← phase_add hi, ← add_assoc _ (2*(_-_))]

theorem term_triple (hp : 5 < p) (hi : i^2 = -1) (hζ : ∀ n : ℕ, ζ^n = i^(rho p n).val)
    (e v : ℕ) :
    pt p (jj (kk (op (-1) (op (ζ^e) seed)))) (ζ^v) = triple p i v (first i e) := by
  have h := word3 hi hζ 1 2 1 e 2 0 v
  have h' := word3 hi hζ 1 2 1 e 2 2 v
  have hb (z : K) (f : ℕ → K) : block 2 z f = kk (op z f) := by
    rw [block_succ 1, block_one]
  simp only [hb, block_one, pow_zero, root2 hp hi hζ] at h h'
  rw [jj, pt_sub, h, h', triple, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun c _ => ?_
  simp only [first, middle, outer, Nat.cast_zero, Nat.cast_ofNat, zero_mul, add_zero, ← sub_mul]
  rw [← phase_add hi, mul_sub (i^_), ← phase_add hi, ← phase_add hi, ← add_assoc _ (2*(_-_))]

def onePhase (i : K) (a : ℕ) := first i 0 a - first i 2 a
def zetaPhase (i : K) (a : ℕ) := (1-i)*first i 3 a + i*first i 0 a - first i 2 a

theorem one (hp : 5 < p) (hi : i^2 = -1) (hζ : ∀ n : ℕ, ζ^n = i^(rho p n).val) (v : ℕ) :
    pt p (jj (kk (kk (jj seed) + op (-1) (jj seed)))) (ζ^v) =
      pair p i v (onePhase i) + triple p i v (onePhase i) := by
  have P₀ := term_pair hp hi hζ 0 v
  have P₂ := term_pair hp hi hζ 2 v
  have T₀ := term_triple hp hi hζ 0 v
  have T₂ := term_triple hp hi hζ 2 v
  simp only [pow_zero, root2 hp hi hζ] at P₀ P₂ T₀ T₂
  rw [kk_add, jj_add, pt_add, show jj (seed : ℕ → K) = op 1 seed - op (-1) seed from rfl]
  simp only [op_sub, kk_sub, jj_sub, pt_sub, P₀, P₂, T₀, T₂]
  simp only [pair, triple, onePhase, sub_mul, sum_sub_distrib]

theorem zeta (hp : 5 < p) (hi : i^2 = -1) (hζ : ∀ n : ℕ, ζ^n = i^(rho p n).val) (v : ℕ) :
    let φ := (1-i) • op (-ζ) seed + i • op 1 seed - op (-1) seed
    pt p (jj (kk (kk φ + op (-1) φ))) (ζ^v) =
      pair p i v (zetaPhase i) + triple p i v (zetaPhase i) := by
  have P₀ := term_pair hp hi hζ 0 v
  have P₂ := term_pair hp hi hζ 2 v
  have P₃ := term_pair hp hi hζ 3 v
  have T₀ := term_triple hp hi hζ 0 v
  have T₂ := term_triple hp hi hζ 2 v
  have T₃ := term_triple hp hi hζ 3 v
  simp only [pow_zero, root2 hp hi hζ, root3 hp hi hζ] at P₀ P₂ P₃ T₀ T₂ T₃
  dsimp only
  simp only [op_add, op_sub, op_smul, kk_add, kk_sub, kk_smul, jj_add, jj_sub, jj_smul,
    pt_add, pt_sub, pt_smul, P₀, P₂, P₃, T₀, T₂, T₃]
  simp only [pair, triple, zetaPhase, sub_mul, add_mul, sum_add_distrib, sum_sub_distrib,
    mul_sum, mul_assoc]

end Four.WeightFour.Last
end
