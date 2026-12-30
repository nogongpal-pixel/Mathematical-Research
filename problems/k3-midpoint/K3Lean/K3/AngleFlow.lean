import K3.Angle
import K3.FlowControl

/-! A discrete half-plane probe by rational angular differences.
The graph may contain edges outside the patch. They carry no flux. -/

open Finset
noncomputable section
namespace K3.Angle
open Energy

variable {g : Graph} {A h L : ℝ}

def sign (g : Graph) (i : Fin g.n) (e : Fin g.m) : ℝ :=
  (if g.src e = i then 1 else 0) - (if g.dst e = i then 1 else 0)

def star (g : Graph) (i : Fin g.n) :=
  univ.filter (fun e => g.src e = i ∨ g.dst e = i)

def mark (p r : Pt) : ℝ := if p = r then 1 else 0

/-- Half-plane drawing with edges oriented clockwise around their source.
The only unpaired endpoints are on the omitted bottom interval.
Interior cells use equal nonzero bottom endpoints. -/
structure Drawing (g : Graph) (s : Fin g.n) (h A : ℝ) where
  P : Fin g.m → Pt
  Q : Fin g.m → Pt
  patch : Finset (Fin g.n)
  center : Fin g.n → ℝ
  left : Fin g.n → ℝ
  right : Fin g.n → ℝ
  source : s ∈ patch
  near : center s ≤ 1
  line : ∀ i ∈ patch, left i ≤ right i ∧ left i ≠ 0 ∧ right i ≠ 0
  unique : ∀ i ∈ patch, (left i < 0 ∧ 0 < right i) ↔ i = s
  boundary : ∀ i ∈ patch, ∀ z : Pt,
    (∑ e, sign g i e * (mark (Q e) z - mark (P e) z)) =
     mark (right i,0) z - mark (left i,0) z
  exterior : ∀ i ∉ patch, ∀ e ∈ star g i,
    P e = Q e ∨ (2 ≤ rad (P e) ∧ 2 ≤ rad (Q e))
  spread : ∀ i ∈ patch, ∀ e ∈ star g i, P e = Q e ∨
    (|center i - rad (P e)| ≤ A*h ∧ |center i - rad (Q e)| ≤ A*h)
  perimeter : ∀ i ∈ patch, (∑ e ∈ star g i, len (P e) (Q e)) ≤ A*h


theorem sign_le (g : Graph) (i : Fin g.n) (e : Fin g.m) : |sign g i e| ≤ 1 := by
  unfold sign
  split <;> split <;> norm_num

theorem div_sum (g : Graph) (q : Fin g.m → ℝ) (i : Fin g.n) :
    g.div q i = ∑ e, sign g i e * q e := by
  simp only [Graph.div, sign, sub_mul, ite_mul, zero_mul, one_mul]

theorem restrict_star (g : Graph) (i : Fin g.n) (f : Fin g.m → ℝ) :
    (∑ e, sign g i e * f e) = ∑ e ∈ star g i, sign g i e * f e := by
  symm
  refine sum_filter_of_ne ?_
  intro e _ hh
  by_contra! he
  exact hh (by simp [sign, he.1, he.2])

namespace Drawing
variable {s : Fin g.n} (D : Drawing g s h A)

def flow (e : Fin g.m) := flux (D.P e) (D.Q e)

theorem cancellation (i : Fin g.n) (hi : i ∈ D.patch) (φ : Pt → ℝ) :
    (∑ e, sign g i e * (φ (D.Q e) - φ (D.P e))) =
    φ (D.right i,0) - φ (D.left i,0) := by
  let V := insert (D.right i,0) (insert (D.left i,0) ((univ.image D.P) ∪ (univ.image D.Q)))
  have hV (p : Pt) (hp : p ∈ V) : (∑ z ∈ V, mark p z * φ z) = φ p := by
    simp [mark, ite_mul, hp]
  have hP (e : Fin g.m) : D.P e ∈ V := by
    exact mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ (mem_univ e))))
  have hQ (e : Fin g.m) : D.Q e ∈ V := by
    exact mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ (mem_univ e))))
  calc
    _ = ∑ e, ∑ z ∈ V, sign g i e * (mark (D.Q e) z - mark (D.P e) z) * φ z := by
      apply sum_congr rfl
      intro e _
      simp only [mul_assoc, ← mul_sum, sub_mul, sum_sub_distrib, hV _ (hQ e), hV _ (hP e)]
    _ = ∑ z ∈ V, (mark (D.right i,0) z - mark (D.left i,0) z) * φ z := by
      rw [sum_comm]
      exact sum_congr rfl fun z _ => by rw [← sum_mul, D.boundary i hi]
    _ = _ := by
      simp only [sub_mul, sum_sub_distrib, hV (D.right i,0) (by simp [V]),
        hV (D.left i,0) (by simp [V])]

theorem source_sum (i : Fin g.n) (hi : i ∈ D.patch) :
    (∑ e, sign g i e * (cut (D.center i) * (angle (D.Q e) - angle (D.P e)))) =
      if i = s then 1 else 0 := by
  have he := D.cancellation i hi angle
  obtain ⟨h, hl, hr⟩ := D.line i hi
  simp only [bottom_jump h hl hr, D.unique i hi] at he
  simp_rw [mul_left_comm (sign g i _) (cut (D.center i)), ← mul_sum, he]
  by_cases eq : i = s
  · rw [eq, cut_one D.near, one_mul]
  simp [eq]

theorem defect (hD : 0 ≤ A*h) (hs : A*h ≤ 1/2) (i : Fin g.n) :
    |(if i = s then 1 else 0) - g.div D.flow i| ≤ 2*A^2*h^2 := by
  rw [div_sum]
  by_cases hi : i ∈ D.patch
  · let U (e : Fin g.m) := cut (D.center i) * (angle (D.Q e) - angle (D.P e))
    have hb (e : Fin g.m) (he : e ∈ star g i) :
        |U e - D.flow e| ≤ 2*(A*h)*len (D.P e) (D.Q e) := by
      rcases D.spread i hi e he with heq|⟨hp,hq⟩
      · simp [U,flow,heq,flux,len]
      exact loss hs hp hq
    rw [← D.source_sum i hi, restrict_star, restrict_star, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ e ∈ star g i, 2*(A*h) * len (D.P e) (D.Q e) := by
        refine sum_le_sum fun e he => ?_
        rw [← mul_sub, abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (sign_le g i e)).trans (hb e he)
      _ = 2*(A*h) * (∑ e ∈ star g i, len (D.P e) (D.Q e)) := (mul_sum _ _ _).symm
      _ ≤ 2*(A*h) * (A*h) := mul_le_mul_of_nonneg_left (D.perimeter i hi)
        (mul_nonneg zero_le_two hD)
      _ = _ := by ring
  · have hn : i ≠ s := by rintro rfl; exact hi D.source
    rw [ite_eq_right hn, restrict_star, sum_eq_zero, sub_zero, abs_zero]
    · positivity
    intro e he
    rcases D.exterior i hi e he with hq|⟨hp,hq⟩
    · simp [flow, hq, flux]
    simp only [flow, flux_zero hp hq, mul_zero]

end Drawing

variable {s : Fin g.n}

/-- Cover drawing edges by shells and cells, allowing multiple coverage.
L is the local aspect ratio. The first coordinate is the narrow direction.
The two conductance conditions distinguish the long and short sides.
Regular polygons use aspect one. -/
structure Shells (D : Drawing g s h A) where
  n : ℕ
  radius : Fin n → ℝ
  aspect : Fin n → ℝ
  sites : Fin n → Finset (Fin g.n)
  sides : Fin n → Fin g.n → Finset (Fin g.m)
  rpos : ∀ b, 0 < radius b
  lpos : ∀ b, 0 < aspect b
  cover : ∀ e, D.P e ≠ D.Q e → ∃ b, ∃ i ∈ sites b, e ∈ sides b i
  count : ∀ b, ((sites b).card : ℝ) ≤ A * radius b ^ 2 * aspect b / h^2
  reach : ∀ b, ∀ i ∈ sites b,
    (∑ e ∈ sides b i, span (D.P e) (D.Q e) (aspect b)) ≤ A*h
  edges : ∀ b, ∀ i ∈ sites b, ∀ e ∈ sides b i,
    (radius b ≤ max (rad (D.P e)) (rad (D.Q e)) ∨ D.P e = D.Q e) ∧
    len (D.P e) (D.Q e) ≤ A*h*g.w e ∧
    aspect b * |(D.P e).2 - (D.Q e).2| ≤ A*h*g.w e

namespace Shells

variable {D : Drawing g s h A} (S : Shells D)

def bill (D : Drawing g s h A) (e : Fin g.m) := D.flow e ^ 2 / g.w e

theorem bill_nonneg (D : Drawing g s h A) (e : Fin g.m) : 0 ≤ bill D e :=
  div_nonneg (sq_nonneg _) (g.positive _).le

theorem site_bound (hh : 0 < h) (hA : 0 ≤ A)
    (b : Fin S.n) (i : Fin g.n) (hi : i ∈ S.sites b) :
    (∑ e ∈ S.sides b i, bill D e) ≤ (A*h)^2 / (S.radius b ^ 2 * S.aspect b) := by
  have hr := S.rpos b
  have hl := S.lpos b
  let C := A*h / (S.radius b ^ 2 * S.aspect b)
  calc
    _ ≤ ∑ e ∈ S.sides b i, C * span (D.P e) (D.Q e) (S.aspect b) := by
      refine sum_le_sum fun e he => ?_
      obtain ⟨h1,h2,h3⟩ := S.edges b i hi e he
      exact pay hl (g.positive e) hr h1 h2 h3
    _ = C * ∑ e ∈ S.sides b i, span (D.P e) (D.Q e) (S.aspect b) := (mul_sum _ _ _).symm
    _ ≤ C * (A*h) := mul_le_mul_of_nonneg_left (S.reach b i hi) (by unfold C; positivity)
    _ = _ := by unfold C; ring

theorem band_bound (hh : 0 < h) (hA : 0 ≤ A) (b : Fin S.n) :
    (∑ i ∈ S.sites b, ∑ e ∈ S.sides b i, bill D e) ≤ A^3 := by
  have hr := S.rpos b
  have hl := S.lpos b
  refine (sum_le_sum (S.site_bound hh hA b)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (S.count b) (by positivity : 0 ≤
    (A*h)^2 / (S.radius b ^ 2 * S.aspect b))).trans_eq ?_
  field_simp

theorem cover_bound :
    g.cost D.flow ≤ ∑ b, ∑ i ∈ S.sites b, ∑ e ∈ S.sides b i, bill D e := by
  let F := fun (e : Fin g.m) (b : Fin S.n) (i : Fin g.n) =>
    if e ∈ S.sides b i then bill D e else 0
  have nn (e b i) : 0 ≤ F e b i := by
    unfold F
    split
    · exact bill_nonneg _ _
    exact le_rfl
  calc
    _ ≤ ∑ e, ∑ b, ∑ i ∈ S.sites b, F e b i := by
      refine sum_le_sum fun e _ => ?_
      have hr (b) (_ : b ∈ (univ : Finset (Fin S.n))) :
          0 ≤ ∑ i ∈ S.sites b, F e b i := sum_nonneg fun i _ => nn _ _ _
      by_cases hq : D.P e = D.Q e
      · simpa [Drawing.flow, hq, flux] using sum_nonneg hr
      obtain ⟨b,i,hi,he⟩ := S.cover e hq
      have hu := (single_le_sum (fun j _ => nn e b j) hi).trans
        (single_le_sum hr (mem_univ b))
      simpa only [F, ite_eq_left he, bill] using hu
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun i _ => by simp [F]

include S in
theorem total_cost (hh : 0 < h) (hA : 0 ≤ A) :
    g.cost D.flow ≤ S.n * A^3 := by
  refine S.cover_bound.trans ((sum_le_sum fun b _ => S.band_bound hh hA b).trans_eq ?_)
  simp

include S in
theorem cost_log (hh : 0 < h) (hA : 0 ≤ A) (hb : (S.n:ℝ) ≤ A*L^2) :
    g.cost D.flow ≤ (A^2*L)^2 := by
  exact (S.total_cost hh hA).trans ((mul_le_mul_of_nonneg_right hb
    (pow_nonneg hA 3)).trans_eq (by ring))

/-- A discrete point source. The estimates use only edge endpoints, sizes,
conductances, and counts. -/
def probe (hh : 0 < h) (hA : 0 ≤ A) (hsmall : A*h ≤ 1/2)
    (hb : (S.n:ℝ) ≤ A*L^2) : Probe g s h L (2*A^2) where
  flow := D.flow
  sink i := g.div D.flow i - (if i = s then 1 else 0)
  balance i := by ring
  size i := by
    rw [abs_sub_comm]
    exact D.defect (mul_nonneg hA hh.le) hsmall _
  resistance := (S.cost_log hh hA hb).trans (by nlinarith only [sq_nonneg (A^2 * L)])

end Shells

theorem div_sub (g : Graph) (p q : Fin g.m → ℝ) (i : Fin g.n) :
    g.div (fun e => p e - q e) i = g.div p i - g.div q i := by
  simp only [div_sum, mul_sub, sum_sub_distrib]

theorem cost_sub (g : Graph) (p q : Fin g.m → ℝ) :
    g.cost (fun e => p e - q e) ≤ 2*g.cost p + 2*g.cost q := by
  unfold Graph.cost
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [sq_nonneg (p e + q e)]) (g.positive e).le

/-- Two half-plane drawings on the same graph furnish the source input
for Flow.Tests. Around a regular interior point one may clip the drawing
to a half-plane through the point, retaining just the portions on that side.
The two patches can overlap. -/
def source {b : Fin g.n} {D : Drawing g s h A} {E : Drawing g b h A}
    (S : Shells D) (T : Shells E) (hh : 0 < h) (hA : 0 ≤ A)
    (hsmall : A*h ≤ 1/2) (hL : 1 ≤ L) (hS : (S.n:ℝ) ≤ A*L^2)
    (hT : (T.n:ℝ) ≤ A*L^2) {C : ℝ} (hC : 4*A^2 ≤ C) :
    ApproxFlow g h (dipole s b) (C*L) where
  q e := D.flow e - E.flow e
  defect i := by
    rw [dipole, div_sub, sub_sub_sub_comm]
    apply (abs_sub _ _).trans
    refine (add_le_add (D.defect (mul_nonneg hA hh.le) hsmall i)
      (E.defect (mul_nonneg hA hh.le) hsmall i)).trans ?_
    have hbig := hC.trans (le_mul_of_one_le_right
      ((mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (sq_nonneg A)).trans hC) hL)
    linarith only [mul_le_mul_of_nonneg_right hbig (sq_nonneg h)]
  cost := by
    refine (cost_sub _ _ _).trans ?_
    have hn : 0 ≤ L := zero_le_one.trans hL
    have hbig := pow_le_pow_left₀ (by positivity : 0 ≤ 4*A^2*L)
      (mul_le_mul_of_nonneg_right hC hn) 2
    linarith only [S.cost_log hh hA hS, T.cost_log hh hA hT, hbig, sq_nonneg (A^2*L)]


/-- A clockwise list of the nondegenerate portions of sides incident to a
cell. A degenerate portion can be omitted. Each edge is listed at most once.
The list closes or it starts and ends at the omitted bottom interval. -/
structure Walk (g : Graph) (P Q : Fin g.m → Pt) (i : Fin g.n) (l r : ℝ) where
  n : ℕ
  e : Fin n ↪ Fin g.m
  pt : ℕ → Pt
  ends : (pt 0 = (l,0) ∧ pt n = (r,0)) ∨ (pt 0 = pt n ∧ l = r)
  covers : ∀ j ∈ star g i, P j ≠ Q j → ∃ x, e x = j
  order : ∀ j : Fin n,
    (g.src (e j) = i ∧ g.dst (e j) ≠ i ∧ P (e j) = pt j ∧ Q (e j) = pt (j.val+1)) ∨
    (g.dst (e j) = i ∧ g.src (e j) ≠ i ∧ Q (e j) = pt j ∧ P (e j) = pt (j.val+1))

namespace Walk
variable {P Q : Fin g.m → Pt} {i : Fin g.n} {l r : ℝ}
  (W : Walk g P Q i l r)

theorem trace (f : Fin g.m → ℝ) (hz : ∀ j, P j = Q j → f j = 0) :
    (∑ j ∈ star g i, f j) = ∑ x : Fin W.n, f (W.e x) := by
  have hsub : univ.map W.e ⊆ star g i := by
    intro j hj
    obtain ⟨x,_,rfl⟩ := mem_map.mp hj
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases W.order x with h|h
    · exact Or.inl h.1
    exact Or.inr h.1
  rw [← sum_subset hsub, sum_map]
  intro j hj hm
  apply hz
  by_contra hn
  obtain ⟨x,rfl⟩ := W.covers j hj hn
  exact hm (mem_map.mpr ⟨x,mem_univ _,rfl⟩)

include W in
theorem boundary (z : Pt) :
    (∑ e, sign g i e * (mark (Q e) z - mark (P e) z)) =
      mark (r,0) z - mark (l,0) z := by
  rw [restrict_star, W.trace _ (fun j h => by simp [h])]
  have hf (x : Fin W.n) :
      sign g i (W.e x) * (mark (Q (W.e x)) z - mark (P (W.e x)) z) =
      mark (W.pt (x.val+1)) z - mark (W.pt x) z := by
    rcases W.order x with ⟨h₁,h₂,h₃,h₄⟩ | ⟨h₁,h₂,h₃,h₄⟩ <;> simp [sign,h₁,h₂,h₃,h₄]
  simp_rw [hf]
  rw [Fin.sum_univ_eq_sum_range (fun j => mark (W.pt (j+1)) z - mark (W.pt j) z),
    Finset.sum_range_sub (fun j => mark (W.pt j) z)]
  rcases W.ends with ⟨ha,hb⟩|⟨ha,hb⟩ <;> simp [ha,hb]

theorem span_eq (L : ℝ) :
    (∑ j ∈ star g i, span (P j) (Q j) L) =
      ∑ j ∈ range W.n, span (W.pt j) (W.pt (j+1)) L := by
  rw [W.trace _ (fun j h => by simp [h,span,len]),
    ← Fin.sum_univ_eq_sum_range (fun j => span (W.pt j) (W.pt (j+1)) L)]
  refine sum_congr rfl fun x _ => ?_
  rcases W.order x with ⟨_,_,hp,hq⟩|⟨_,_,hq,hp⟩
  · rw [hp,hq]
  · rw [hp,hq,span,len_comm,abs_sub_comm,← span]

/-- A coordinate rises and then falls along a clockwise traversal started
at the lower left corner. Extra vertices splitting a side are allowed. -/
structure Excursion (n : ℕ) (x : ℕ → ℝ) (width : ℝ) where
  turn : ℕ
  inside : turn ≤ n
  first : x turn - x 0 ≤ width
  last : x turn - x n ≤ width
  rise : ∀ j < turn, x j ≤ x (j+1)
  fall : ∀ j < n, turn ≤ j → x (j+1) ≤ x j

theorem variation {n : ℕ} {x : ℕ → ℝ} {width : ℝ} (E : Excursion n x width) :
    (∑ j ∈ range n, |x j - x (j+1)|) ≤ 2 * width := by
  let p : ℕ → ℝ := fun j => if j ≤ E.turn then x j else 2*x E.turn - x j
  have h (j : ℕ) (hj : j ∈ range n) : |x j - x (j+1)| = p (j+1) - p j := by
    have hn := mem_range.mp hj
    rcases lt_trichotomy j E.turn with ha | ha | ha
    · rw [abs_of_nonpos (sub_nonpos.mpr (E.rise j ha))]
      simp only [p,ite_eq_left ha.le,ite_eq_left (show j+1 ≤ E.turn from ha)]
      ring
    · subst j
      rw [abs_of_nonneg (sub_nonneg.mpr (E.fall _ hn le_rfl))]
      simp [p]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr (E.fall _ hn ha.le))]
      simp only [p,ite_eq_right ha.not_ge,ite_eq_right (show ¬j+1 ≤ E.turn by omega)]
      ring
  rw [sum_congr rfl h, Finset.sum_range_sub]
  have hp : p n = 2*x E.turn - x n := by
    rcases E.inside.eq_or_lt with e|e
    · simp [p,e]
      ring
    simp [p,e.not_ge]
  rw [hp,show p 0 = x 0 by simp [p]]
  linarith only [E.first,E.last]

theorem rectangle {width height : ℝ}
    (X : Excursion W.n (fun j => (W.pt j).1) width)
    (Y : Excursion W.n (fun j => (W.pt j).2) height) {L : ℝ} (hL : 0 ≤ L) :
    (∑ j ∈ star g i, span (P j) (Q j) L) ≤ 2*height + 2*(1+L)*width := by
  have hx := variation X
  have hy := variation Y
  rw [W.span_eq]
  simp only [span,len,sum_add_distrib,← mul_sum]
  linarith only [hx,hy,mul_le_mul_of_nonneg_left hx hL]

theorem perimeter {width height : ℝ}
    (X : Excursion W.n (fun j => (W.pt j).1) width)
    (Y : Excursion W.n (fun j => (W.pt j).2) height) :
    (∑ j ∈ star g i, len (P j) (Q j)) ≤ 2*height + 2*width := by
  simpa [span] using W.rectangle X Y (le_refl (0:ℝ))

end Walk

theorem len_tri (p q r : Pt) : len p r ≤ len p q + len q r := by
  unfold len
  linarith only [abs_sub_le p.1 q.1 r.1,abs_sub_le p.2 q.2 r.2]

namespace Walk
variable {P Q : Fin g.m → Pt} {i : Fin g.n} {l r : ℝ}
  (W : Walk g P Q i l r)

theorem extent {δ : ℝ} (h : (∑ j ∈ star g i, len (P j) (Q j)) ≤ δ)
    {m : ℕ} (hm : m ≤ W.n) : len (W.pt 0) (W.pt m) ≤ δ := by
  have eq : (∑ j ∈ star g i, len (P j) (Q j)) =
      ∑ j ∈ range W.n, len (W.pt j) (W.pt (j+1)) := by
    simpa [span] using W.span_eq 0
  rw [eq] at h
  have ht : len (W.pt 0) (W.pt m) ≤ ∑ j ∈ range m, len (W.pt j) (W.pt (j+1)) := by
    clear hm
    induction m with
    | zero => simp [len]
    | succ m ih =>
      rw [sum_range_succ]
      exact (len_tri _ (W.pt m) _).trans (add_le_add ih le_rfl)
  exact ht.trans ((sum_le_sum_of_subset_of_nonneg (range_mono hm)
    (fun _ _ _ => len_nonneg _ _)).trans h)

theorem near {δ : ℝ} (h : (∑ j ∈ star g i, len (P j) (Q j)) ≤ δ)
    (hl : l < 0) (hr : 0 < r) : rad (W.pt 0) ≤ δ := by
  have hh := W.extent h (le_refl W.n)
  rcases W.ends with ⟨h₀,h₁⟩|⟨_,h₁⟩
  · rw [h₀,h₁] at hh
    rw [h₀]
    simp only [rad,len,sub_zero,abs_zero,add_zero,abs_of_neg hl,
      abs_of_neg (sub_neg.mpr (hl.trans hr))] at *
    linarith only [hr,hh]
  linarith only [hl,hr,h₁]

theorem spread {δ : ℝ} (h : (∑ j ∈ star g i, len (P j) (Q j)) ≤ δ)
    {e : Fin g.m} (he : e ∈ star g i) (hne : P e ≠ Q e) :
    |rad (W.pt 0) - rad (P e)| ≤ δ ∧ |rad (W.pt 0) - rad (Q e)| ≤ δ := by
  obtain ⟨x,rfl⟩ := W.covers e he hne
  have h₁ := (rad_lip _ _).trans (W.extent h x.isLt.le)
  have h₂ := (rad_lip _ _).trans (W.extent h x.isLt)
  rcases W.order x with ⟨_,_,hp,hq⟩|⟨_,_,hq,hp⟩
  · rw [hp,hq]
    exact ⟨h₁,h₂⟩
  rw [hp,hq]
  exact ⟨h₂,h₁⟩

end Walk

/-- Polygonal cells with a clockwise traversal starting at a corner
from which both coordinates have one rise and one fall. This includes
bottom-truncated source rectangles and allows arbitrary side subdivisions. -/
structure Boxes (g : Graph) (s : Fin g.n) (h A : ℝ) where
  P : Fin g.m → Pt
  Q : Fin g.m → Pt
  patch : Finset (Fin g.n)
  left : Fin g.n → ℝ
  right : Fin g.n → ℝ
  source : s ∈ patch
  line : ∀ i ∈ patch, left i ≤ right i ∧ left i ≠ 0 ∧ right i ≠ 0
  unique : ∀ i ∈ patch, (left i < 0 ∧ 0 < right i) ↔ i = s
  exterior : ∀ i ∉ patch, ∀ e ∈ star g i,
    P e = Q e ∨ (2 ≤ rad (P e) ∧ 2 ≤ rad (Q e))
  walk : ∀ i ∈ patch, Walk g P Q i (left i) (right i)
  width : Fin g.n → ℝ
  height : Fin g.n → ℝ
  horiz : ∀ i, ∀ hi : i ∈ patch, Walk.Excursion (walk i hi).n
    (fun j => ((walk i hi).pt j).1) (width i)
  vert : ∀ i, ∀ hi : i ∈ patch, Walk.Excursion (walk i hi).n
    (fun j => ((walk i hi).pt j).2) (height i)
  small : ∀ i ∈ patch, 2*height i + 2*width i ≤ A*h

namespace Boxes
variable (B : Boxes g s h A)

theorem perimeter (i : Fin g.n) (hi : i ∈ B.patch) :
    (∑ e ∈ star g i, len (B.P e) (B.Q e)) ≤ A*h :=
  ((B.walk i hi).perimeter (B.horiz i hi) (B.vert i hi)).trans (B.small i hi)

def drawing (hsmall : A*h ≤ 1/2) : Drawing g s h A where
  P := B.P
  Q := B.Q
  patch := B.patch
  center i := if hi : i ∈ B.patch then rad ((B.walk i hi).pt 0) else 0
  left := B.left
  right := B.right
  source := B.source
  near := by
    rw [dite_eq_left B.source]
    obtain ⟨hl,hr⟩ := (B.unique s B.source).mpr rfl
    exact ((B.walk s B.source).near (B.perimeter s B.source) hl hr).trans
      (hsmall.trans (by norm_num))
  line := B.line
  unique := B.unique
  boundary i hi := (B.walk i hi).boundary
  exterior := B.exterior
  spread i hi e he := by
    rw [dite_eq_left hi]
    exact or_iff_not_imp_left.mpr ((B.walk i hi).spread (B.perimeter i hi) he)
  perimeter := B.perimeter

theorem reach {i : Fin g.n} (hi : i ∈ B.patch) {edges : Finset (Fin g.m)}
    (he : edges ⊆ star g i) {R : ℝ} (hr : 0 ≤ R)
    (size : 2*B.height i + 2*(1+R)*B.width i ≤ A*h) :
    (∑ e ∈ edges, span (B.P e) (B.Q e) R) ≤ A*h :=
  (sum_le_sum_of_subset_of_nonneg he (fun _ _ _ =>
    add_nonneg (len_nonneg _ _) (mul_nonneg hr (abs_nonneg _)))).trans
    (((B.walk i hi).rectangle (B.horiz i hi) (B.vert i hi) hr).trans size)

end Boxes

namespace Boxes

/-- Data used to bound the cost of the endpoint construction. Each included
side belongs to its cell. Counts are by shell. A vertical side needs the
large conductance proportional to the aspect ratio. A horizontal overlap
needs only the conductance proportional to its length. -/
structure Cover (B : Boxes g s h A) where
  n : ℕ
  radius : Fin n → ℝ
  aspect : Fin n → ℝ
  sites : Fin n → Finset (Fin g.n)
  sides : Fin n → Fin g.n → Finset (Fin g.m)
  rpos : ∀ b, 0 < radius b
  lpos : ∀ b, 1 ≤ aspect b
  localSites : ∀ b, sites b ⊆ B.patch
  incident : ∀ b, ∀ i ∈ sites b, sides b i ⊆ star g i
  cover : ∀ e, B.P e ≠ B.Q e → ∃ b, ∃ i ∈ sites b, e ∈ sides b i
  count : ∀ b, ((sites b).card : ℝ) ≤ A * radius b ^ 2 * aspect b / h^2
  size : ∀ b, ∀ i ∈ sites b, 2*B.height i + 2*(1+aspect b)*B.width i ≤ A*h
  distance : ∀ b, ∀ i ∈ sites b, ∀ e ∈ sides b i,
    radius b ≤ max (rad (B.P e)) (rad (B.Q e)) ∨ B.P e = B.Q e
  conductance : ∀ b, ∀ i ∈ sites b, ∀ e ∈ sides b i,
    ((B.P e).2 = (B.Q e).2 ∧ |(B.P e).1 - (B.Q e).1| ≤ A*h*g.w e) ∨
    aspect b * len (B.P e) (B.Q e) ≤ A*h*g.w e

namespace Cover

variable {B : Boxes g s h A} (C : Cover B)

def shells (hsmall : A*h ≤ 1/2) : Shells (B.drawing hsmall) where
  n := C.n
  radius := C.radius
  aspect := C.aspect
  sites := C.sites
  sides := C.sides
  rpos := C.rpos
  lpos b := zero_lt_one.trans_le (C.lpos b)
  cover := C.cover
  count := C.count
  reach b i hi := B.reach (C.localSites b hi) (C.incident b i hi)
    (zero_le_one.trans (C.lpos b)) (C.size b i hi)
  edges b i hi e he := by
    refine ⟨C.distance b i hi e he, ?_⟩
    change len (B.P e) (B.Q e) ≤ A*h*g.w e ∧
      C.aspect b * |(B.P e).2 - (B.Q e).2| ≤ A*h*g.w e
    rcases C.conductance b i hi e he with ⟨eq,hc⟩|hc
    · simp only [len,eq,sub_self,abs_zero,add_zero,mul_zero]
      exact ⟨hc,(abs_nonneg _).trans hc⟩
    · have h₀ : 0 ≤ C.aspect b := zero_le_one.trans (C.lpos b)
      exact ⟨(le_mul_of_one_le_left (len_nonneg _ _) (C.lpos b)).trans hc,
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) h₀).trans hc⟩

end Cover
end Boxes

/-- Unit transfer between two anchored points directly from rectangular
walks and geometric shell tests, with no assumed flow or cost. -/
def box_source {b : Fin g.n} {D : Boxes g s h A} {E : Boxes g b h A}
    (S : Boxes.Cover D) (T : Boxes.Cover E)
    (hh : 0 < h) (hA : 0 ≤ A) (hsmall : A*h ≤ 1/2)
    (hL : 1 ≤ L) (hS : (S.n:ℝ) ≤ A*L^2) (hT : (T.n:ℝ) ≤ A*L^2)
    {C : ℝ} (hC : 4*A^2 ≤ C) :
    ApproxFlow g h (dipole s b) (C*L) :=
  source (S.shells hsmall) (T.shells hsmall) hh hA hsmall hL hS hT hC

end K3.Angle
