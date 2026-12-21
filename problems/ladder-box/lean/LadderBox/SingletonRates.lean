import LadderBox.RateMoments

/-!
# Singleton rate formulas of Section 6

The W and W₂ sums are expressed using the first and second power sums.
At a tie the lower endpoint exceeds the upper endpoint by two. The d
terms restore zero in that case.
-/

noncomputable section
namespace LadderBox.Rates
set_option maxHeartbeats 800000

def s₂_single (u : ℝ) := u*(u+1)*(2*u+1)/6

def X (_n k _p d _e : ℝ) := k*(1+d)
def Y (n k _p d _e : ℝ) := (n-k)*(1-d)
def Z (n _k p d _e : ℝ) := p*(1-d)+(n-p)*(1+d)
def W (n k p d _e : ℝ) := ((n-k)*(n-k-1)-(n-p)*(n-p+1))/2+(n-p)*d

def X₂ (n k p d e : ℝ) := k*X n k p d e
def Y₂ (n k p d e : ℝ) := (n-k)*Y n k p d e
def Z₂ (n _k p d _e : ℝ) := p^2*(1-d)+(n-p)^2*(1+d)
def W₂ (n k p d _e : ℝ) := s₂_single (n-k-1)-s₂_single (n-p)+(n-p)^2*d

def kY (n k p d e : ℝ) := k*Y n k p d e
def BX (n k p d e : ℝ) := (2*k-n)*X n k p d e
def BY (n k p d e : ℝ) := (2*k-n)*Y n k p d e
def BZ (n k p d e : ℝ) := (2*k-n)*Z n k p d e
def BW (n k p d e : ℝ) := (2*k-n)*W n k p d e

theorem mean_X {n : ℕ} (hn : 0<n) :
    mean n (X n) = M n := by
  refine (mean_formula hn (X n) ((n:ℝ)/2) (-1/2) 0 0 0 0
    ((n:ℝ)/2) 0 0 0 ?_ ?_ ?_).trans ?_
  · intro h s
    unfold sym X
    ring
  · intro s
    unfold sym X
    ring
  · intro s
    unfold sym X
    ring
  · unfold M
    ring

theorem mean_X₂ {n : ℕ} (hn : 0<n) :
    mean n (X₂ n) = J n + M n := by
  refine (mean_formula hn (X₂ n) ((n:ℝ)^2/4) (-(n:ℝ)/2) (1/4) 0 (1/4) 0
    ((n:ℝ)^2/4) (1/4) 0 0 ?_ ?_ ?_).trans ?_
  · intro h s
    unfold sym X₂ X
    ring
  · intro s
    unfold sym X₂ X
    ring
  · intro s
    unfold sym X₂ X
    ring
  · unfold M J P U
    have hd := den_ne_zero hn
    have hd₂ : (n:ℝ)*2 - 1 ≠ 0 := by rw [mul_comm]; exact hd
    field_simp [hd₂]
    ring

theorem mean_W₂ {n : ℕ} (hn : 0<n) :
    mean n (W₂ n) = ((n:ℝ)+1)*(3*n^2+n-1)*U n/(3*n) - (n:ℝ)*(n+1)/4 := by
  refine (mean_formula hn (W₂ n) (-(n:ℝ)^2/4) ((3*(n:ℝ)^2 + 2)/12) (-1/4) (1/12) (-1/4) (1/4)
    ((n:ℝ)^2/4) (1/4) 0 0 ?_ ?_ ?_).trans ?_
  · intro h s
    unfold sym W₂ s₂_single
    ring
  · intro s
    unfold sym W₂ s₂_single
    ring
  · intro s
    unfold sym W₂ s₂_single
    ring
  · unfold U
    have hd := den_ne_zero hn
    have hd₂ : (n:ℝ)*2 - 1 ≠ 0 := by rw [mul_comm]; exact hd
    field_simp [hd₂]
    ring

theorem mean_BW {n : ℕ} (hn : 0<n) :
    mean n (BW n) = -J n := by
  refine (mean_formula hn (BW n) 0 ((n:ℝ)/2) (-(n:ℝ)/2) 0 (1/2) (-1/2)
    0 (-1/2) 0 0 ?_ ?_ ?_).trans ?_
  · intro h s
    unfold sym BW W
    ring
  · intro s
    unfold sym BW W
    ring
  · intro s
    unfold sym BW W
    ring
  · unfold J P U
    have hd := den_ne_zero hn
    have hd₂ : (n:ℝ)*2 - 1 ≠ 0 := by rw [mul_comm]; exact hd
    field_simp [hd₂]
    ring


theorem mean_Y {n : ℕ} (hn : 0<n) :
    mean n (Y n) = M n := by
  let N := (n : ℝ)
  refine (mean_formula hn (Y n) (N/2) (1/2) 0 0 0 0 (-N/2) 0 0 0
    ?_ ?_ ?_).trans ?_
  all_goals try unfold N
  · intro h s; unfold sym Y; ring
  · intro s; unfold sym Y; ring
  · intro s; unfold sym Y; ring
  · have hd := den_ne_zero hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hp : (n : ℝ) + 1 ≠ 0 := by positivity
    unfold M
    have hd₂ : (n:ℝ)*2 - 1 ≠ 0 := by rw [mul_comm]; exact hd
    field_simp [hd₂]
    ring

theorem mean_Z {n : ℕ} (hn : 0<n) :
    mean n (Z n) = (n:ℝ) := by
  let N := (n : ℝ)
  refine (mean_formula hn (Z n) (N) 0 0 0 0 0 0 0 0 0
    ?_ ?_ ?_).trans ?_
  all_goals try unfold N
  · intro h s; unfold sym Z; ring
  · intro s; unfold sym Z; ring
  · intro s; unfold sym Z; ring
  · have hd := den_ne_zero hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hp : (n : ℝ) + 1 ≠ 0 := by positivity
    have hd₂ : (n:ℝ)*2 - 1 ≠ 0 := by rw [mul_comm]; exact hd
    field_simp [hd₂]
    ring

theorem mean_W {n : ℕ} (hn : 0<n) :
    mean n (W n) = (n:ℝ)/2*(((n:ℝ)+1)*tieMass n-1) := by
  let N := (n : ℝ)
  refine (mean_formula hn (W n) (-N/2) (N/2) 0 0 0 0 (N/2) 0 0 0
    ?_ ?_ ?_).trans ?_
  all_goals try unfold N
  · intro h s; unfold sym W; ring
  · intro s; unfold sym W; ring
  · intro s; unfold sym W; ring
  · have hd := den_ne_zero hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hp : (n : ℝ) + 1 ≠ 0 := by positivity
    have hd₂ : (n:ℝ)*2 - 1 ≠ 0 := by rw [mul_comm]; exact hd
    field_simp [hd₂]
    ring

theorem mean_Y₂ {n : ℕ} (hn : 0<n) :
    mean n (Y₂ n) = J n + M n + 2*P n := by
  let N := (n : ℝ)
  refine (mean_formula hn (Y₂ n) (N^2/4) (N/2) (1/4) 0 (1/4) 0 (-N^2/4) (-1/4) 0 0
    ?_ ?_ ?_).trans ?_
  all_goals try unfold N
  · intro h s; unfold sym Y₂ Y; ring
  · intro s; unfold sym Y₂ Y; ring
  · intro s; unfold sym Y₂ Y; ring
  · have hd := den_ne_zero hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hp : (n : ℝ) + 1 ≠ 0 := by positivity
    unfold M J P U
    have hd₂ : (n:ℝ)*2 - 1 ≠ 0 := by rw [mul_comm]; exact hd
    field_simp [hd₂]
    ring

theorem mean_Z₂ {n : ℕ} (hn : 0<n) :
    mean n (Z₂ n) = (n:ℝ)*(n+1)/2 := by
  let N := (n : ℝ)
  refine (mean_formula hn (Z₂ n) (N^2/2) 0 (1/2) 0 (1/2) 0 0 0 0 0
    ?_ ?_ ?_).trans ?_
  all_goals try unfold N
  · intro h s; unfold sym Z₂; ring
  · intro s; unfold sym Z₂; ring
  · intro s; unfold sym Z₂; ring
  · have hd := den_ne_zero hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hp : (n : ℝ) + 1 ≠ 0 := by positivity
    have hd₂ : (n:ℝ)*2 - 1 ≠ 0 := by rw [mul_comm]; exact hd
    field_simp [hd₂]
    ring

theorem mean_kY {n : ℕ} (hn : 0<n) :
    mean n (kY n) = J n := by
  let N := (n : ℝ)
  refine (mean_formula hn (kY n) (N^2/4) 0 (-1/4) 0 (-1/4) 0 (-N^2/4) (1/4) 0 0
    ?_ ?_ ?_).trans ?_
  all_goals try unfold N
  · intro h s; unfold sym kY Y; ring
  · intro s; unfold sym kY Y; ring
  · intro s; unfold sym kY Y; ring
  · have hd := den_ne_zero hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hp : (n : ℝ) + 1 ≠ 0 := by positivity
    unfold J P U
    have hd₂ : (n:ℝ)*2 - 1 ≠ 0 := by rw [mul_comm]; exact hd
    field_simp [hd₂]
    ring

theorem mean_BX {n : ℕ} (hn : 0<n) :
    mean n (BX n) = M n - 2*P n := by
  let N := (n : ℝ)
  refine (mean_formula hn (BX n) 0 (-N/2) (1/2) 0 (1/2) 0 0 (1/2) 0 0
    ?_ ?_ ?_).trans ?_
  all_goals try unfold N
  · intro h s; unfold sym BX X; ring
  · intro s; unfold sym BX X; ring
  · intro s; unfold sym BX X; ring
  · have hd := den_ne_zero hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hp : (n : ℝ) + 1 ≠ 0 := by positivity
    unfold M P U
    have hd₂ : (n:ℝ)*2 - 1 ≠ 0 := by rw [mul_comm]; exact hd
    field_simp [hd₂]
    ring

theorem mean_BY {n : ℕ} (hn : 0<n) :
    mean n (BY n) = -M n - 2*P n := by
  let N := (n : ℝ)
  refine (mean_formula hn (BY n) 0 (-N/2) (-1/2) 0 (-1/2) 0 0 (1/2) 0 0
    ?_ ?_ ?_).trans ?_
  all_goals try unfold N
  · intro h s; unfold sym BY Y; ring
  · intro s; unfold sym BY Y; ring
  · intro s; unfold sym BY Y; ring
  · have hd := den_ne_zero hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hp : (n : ℝ) + 1 ≠ 0 := by positivity
    unfold M P U
    have hd₂ : (n:ℝ)*2 - 1 ≠ 0 := by rw [mul_comm]; exact hd
    field_simp [hd₂]
    ring

theorem mean_BZ {n : ℕ} (hn : 0<n) :
    mean n (BZ n) = -4*D n := by
  let N := (n : ℝ)
  refine (mean_formula hn (BZ n) 0 (-N) 0 0 0 0 0 (-1) 0 0
    ?_ ?_ ?_).trans ?_
  all_goals try unfold N
  · intro h s; unfold sym BZ Z; ring
  · intro s; unfold sym BZ Z; ring
  · intro s; unfold sym BZ Z; ring
  · have hd := den_ne_zero hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hp : (n : ℝ) + 1 ≠ 0 := by positivity
    unfold D U
    have hd₂ : (n:ℝ)*2 - 1 ≠ 0 := by rw [mul_comm]; exact hd
    field_simp [hd₂]
    ring

end LadderBox.Rates
end
