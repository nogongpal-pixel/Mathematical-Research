import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A rational angular coordinate for flows in a half-plane. -/
noncomputable section
namespace K3.Angle

abbrev Pt := ℝ × ℝ
def rad (p : Pt) := |p.1| + |p.2|
def len (p q : Pt) := |p.1-q.1| + |p.2-q.2|
def angle (p : Pt) := p.1 / (2*rad p)
def cut (x : ℝ) := max 0 (min 1 (2 - x))
def scale (p q : Pt) := (cut (rad p) + cut (rad q)) / 2
def flux (p q : Pt) := scale p q * (angle q - angle p)

theorem rad_nonneg (p : Pt) : 0 ≤ rad p := add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem len_nonneg (p q : Pt) : 0 ≤ len p q := add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem len_comm (p q : Pt) : len p q = len q p := by
  unfold len
  rw [abs_sub_comm p.1, abs_sub_comm p.2]

theorem rad_lip (p q : Pt) : |rad p - rad q| ≤ len p q := by
  unfold rad len
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add (abs_abs_sub_abs_le_abs_sub _ _)
    (abs_abs_sub_abs_le_abs_sub _ _))

theorem angle_bound (p : Pt) : |angle p| ≤ 1/2 := by
  rcases (rad_nonneg p).eq_or_lt with hp|hp
  · simp [angle, ← hp]
  unfold angle
  rw [abs_div, abs_of_pos (show 0 < 2 * rad p by positivity), div_le_iff₀ (by positivity)]
  unfold rad
  linarith only [abs_nonneg p.2]

theorem angle_mul (p : Pt) : rad p * angle p = p.1 / 2 := by
  rcases (rad_nonneg p).eq_or_lt with hp|hp
  · have hz : p.1 = 0 := abs_eq_zero.mp (by
      unfold rad at hp
      linarith only [hp, abs_nonneg p.1, abs_nonneg p.2])
    rw [hz, ← hp, zero_mul, zero_div]
  unfold angle
  field_simp

theorem angle_left (p q : Pt) : rad p * |angle q - angle p| ≤ len p q := by
  have identity : rad p * (angle q - angle p) =
      (q.1-p.1) / 2 + (rad p - rad q) * angle q := by
    linarith only [angle_mul p, angle_mul q]
  rw [← abs_of_nonneg (rad_nonneg p), ← abs_mul, identity]
  apply (abs_add_le _ _).trans
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2), abs_mul, abs_sub_comm q.1]
  have h := mul_le_mul (rad_lip p q) (angle_bound q) (abs_nonneg _) (len_nonneg p q)
  unfold len at *
  linarith only [h, abs_nonneg (p.2-q.2)]

theorem angle_max (p q : Pt) :
    max (rad p) (rad q) * |angle q - angle p| ≤ len p q := by
  rcases le_total (rad q) (rad p) with h|h
  · rw [max_eq_left h]
    exact angle_left p q
  rw [max_eq_right h, abs_sub_comm, len_comm]
  exact angle_left q p

theorem bottom_left {v : ℝ} (hv : v < 0) : angle (v,0) = -(1/2) := by
  simp only [angle, rad, abs_of_neg hv, abs_zero, add_zero]
  have hn := hv.ne
  field_simp

theorem bottom_right {v : ℝ} (hv : 0 < v) : angle (v,0) = 1/2 := by
  simp only [angle, rad, abs_of_pos hv, abs_zero, add_zero]
  field_simp

/-- The missing bottom side contributes one unit on the unique interval
straddling zero. Bottom segments strictly on one side have zero jump. -/
theorem bottom_jump {u v : ℝ} (hle : u ≤ v) (hu : u ≠ 0) (hv : v ≠ 0) :
    angle (v,0) - angle (u,0) = if u < 0 ∧ 0 < v then 1 else 0 := by
  rcases lt_or_gt_of_ne hu with h|h
  · rcases lt_or_gt_of_ne hv with f|f
    · simp [bottom_left h,bottom_left f,not_lt_of_ge f.le]
    simp [bottom_left h,bottom_right f,h,f]
    ring
  simp [bottom_right h,bottom_right (h.trans_le hle),not_lt_of_ge h.le]

theorem cut_nonneg (x : ℝ) : 0 ≤ cut x := le_max_left _ _
theorem cut_le (x : ℝ) : cut x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)
theorem cut_one {x : ℝ} (h : x ≤ 1) : cut x = 1 :=
  (congrArg (max (0:ℝ)) (min_eq_left (show 1 ≤ 2-x by linarith))).trans
    (max_eq_right zero_le_one)
theorem cut_zero {x : ℝ} (h : 2 ≤ x) : cut x = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

theorem cut_lip (x y : ℝ) : |cut x - cut y| ≤ |x - y| := by
  unfold cut
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · simpa only [sub_self, abs_zero] using abs_nonneg (x-y)
  · refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
    · simpa only [sub_self, abs_zero] using abs_nonneg (x-y)
    rw [sub_sub_sub_cancel_left, abs_sub_comm]

theorem flux_reverse (p q : Pt) : flux p q = -flux q p := by
  unfold flux scale
  ring

theorem flux_zero {p q : Pt} (hp : 2 ≤ rad p) (hq : 2 ≤ rad q) : flux p q = 0 := by
  simp [flux, scale, cut_zero hp, cut_zero hq]

theorem flux_le (p q : Pt) : |flux p q| ≤ |angle q - angle p| := by
  have hn : 0 ≤ scale p q := by unfold scale; linarith [cut_nonneg (rad p),cut_nonneg (rad q)]
  have h1 : scale p q ≤ 1 := by unfold scale; linarith [cut_le (rad p),cut_le (rad q)]
  rw [flux, abs_mul, abs_of_nonneg hn]
  exact mul_le_of_le_one_left (abs_nonneg _) h1

theorem flux_bound (p q : Pt) : max (rad p) (rad q) * |flux p q| ≤ len p q :=
  (mul_le_mul_of_nonneg_left (flux_le p q)
    ((rad_nonneg p).trans (le_max_left _ _))).trans (angle_max p q)

/-- The cutoff is constant at the source and varies only for radii at
least one. Replacing its edge average by a cell value costs the product
of the radial spread and the edge length. -/
theorem loss {p q : Pt} {c ε : ℝ} (hs : ε ≤ 1/2)
    (hp : |c - rad p| ≤ ε) (hq : |c - rad q| ≤ ε) :
    |cut c * (angle q - angle p) - flux p q| ≤ 2*ε * len p q := by
  have he := (abs_nonneg _).trans hp
  rw [flux, ← sub_mul, abs_mul]
  by_cases hm : max (rad p) (rad q) ≤ 1/2
  · have h₁ := (max_le_iff.mp hm).1
    have h₂ := (max_le_iff.mp hm).2
    have hc : c ≤ 1 := by linarith only [h₁, hs, abs_le.mp hp]
    rw [scale, cut_one hc, cut_one (show rad p ≤ 1 by linarith),
      cut_one (show rad q ≤ 1 by linarith)]
    norm_num
    exact mul_nonneg (by positivity) (len_nonneg p q)
  have h : |cut c - scale p q| ≤ ε := by
    unfold scale
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp ((cut_lip c (rad p)).trans hp),
      abs_le.mp ((cut_lip c (rad q)).trans hq)]
  have h1 : |angle q - angle p| ≤ 2 * len p q := by
    linarith only [angle_max p q, mul_le_mul_of_nonneg_right (le_of_not_ge hm)
      (abs_nonneg (angle q - angle p))]
  exact (mul_le_mul h h1 (abs_nonneg _) he).trans_eq (by ring)

/-- Length with extra weight in the narrow direction of each rectangle.
The parameter L is the local aspect ratio. -/
def span (p q : Pt) (L : ℝ) := len p q + L * |p.1 - q.1|

/-- The two edge tests give the right aspect ratio in both directions.
For vertical edges one needs the factor L in the conductance. For
horizontal edges one needs only a bound proportional to the length. -/
theorem pay {p q : Pt} {L w R D : ℝ} (hL : 0 < L) (hw : 0 < w)
    (hR : 0 < R) (hr : R ≤ max (rad p) (rad q) ∨ p = q)
    (hwidth : len p q ≤ D*w) (hheight : L*|p.2-q.2| ≤ D*w) :
    flux p q ^ 2 / w ≤ D / (R^2 * L) * span p q L := by
  rcases hr with hr|rfl
  · have hf := (mul_le_mul_of_nonneg_right hr (abs_nonneg _)).trans (flux_bound p q)
    have hs := pow_le_pow_left₀ (mul_nonneg hR.le (abs_nonneg _)) hf 2
    rw [mul_pow, sq_abs] at hs
    have hy := mul_le_mul_of_nonneg_right hheight (len_nonneg p q)
    have hx := mul_le_mul_of_nonneg_right hwidth (mul_nonneg hL.le (abs_nonneg (p.1-q.1)))
    have heq : L * len p q ^ 2 ≤ D*w * span p q L := by
      unfold span len at *
      linarith only [hy,hx]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hw (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hs hL.le, heq]
  simp [flux,span,len]

end K3.Angle
