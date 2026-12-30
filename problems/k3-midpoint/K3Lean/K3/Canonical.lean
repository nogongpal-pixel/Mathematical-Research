import K3.FacetArea

/-! A comparison diagram determines a finite graph. Each admissible unordered
pair on a facet contributes one edge. Symmetry identifies all sites in a
permutation orbit through additional edges of unit conductance. -/
noncomputable section
open scoped Classical
open Posture
namespace K3.Canonical
open K3.Cone K3.Cone.Facet

variable {k : ℕ} {v : Point k → ℝ} {i j : Point k} {r : Fin 4} {w : ℝ}

private theorem max_pos [NeZero k] (i : Point k) (r : Fin 4)
    (hi : ∀ m, i m ≤ i r) : 0 < i r := by
  obtain ⟨m,hm⟩ := i.exists_pos
  exact hm.trans_le (hi m)

/-- Restricting two distinct co-maximal sites to the facet leaves a
nonconstant difference of affine costs. -/
theorem grad_ne (σ : Equiv.Perm (Fin 4)) (hne : i ≠ j)
    (hi : ∀ m, i m ≤ i (σ 0)) (hj : ∀ m, j m ≤ j (σ 0)) : grad σ i j ≠ 0 := by
  by_cases hk : k = 0
  · subst k
    exact (hne (Subsingleton.elim _ _)).elim
  let : NeZero k := ⟨hk⟩
  intro hg
  have h₁ := sub_eq_zero.mp (show delta i j (σ 1) - delta i j (σ 3) = 0
    from congrArg Prod.fst hg)
  have h₂ := sub_eq_zero.mp (show delta i j (σ 2) - delta i j (σ 3) = 0
    from congrArg Prod.snd hg)
  have hd : ∀ m, m ≠ σ 0 → delta i j m = delta i j (σ 3) := by
    intro m hm
    obtain ⟨m,rfl⟩ := σ.surjective m
    fin_cases m
    · exact (hm rfl).elim
    · exact h₁
    · exact h₂
    · rfl
  obtain ⟨x,hx⟩ := i.exists_eq_zero
  obtain ⟨y,hy⟩ := j.exists_eq_zero
  have hx' : x ≠ σ 0 := fun h => (max_pos i _ hi).ne' (h ▸ hx)
  have hy' : y ≠ σ 0 := fun h => (max_pos j _ hj).ne' (h ▸ hy)
  have ht : delta i j (σ 3) = 0 := by
    have hxy := hd x hx'
    have hyx := hd y hy'
    unfold delta coord at *
    rw [hx, Nat.cast_zero, zero_div, sub_zero] at hxy
    rw [hy, Nat.cast_zero, zero_div, zero_sub] at hyx
    exact le_antisymm (hyx ▸ neg_nonpos.mpr (by positivity))
      (hxy ▸ by positivity)
  have hrest (m : Fin 4) (hm : m ≠ σ 0) : i m = j m := by
    have h := (sub_eq_zero.mp ((hd m hm).trans ht)).symm
    exact Nat.cast_injective (div_left_inj' (Nat.cast_ne_zero.mpr hk : (k : ℝ) ≠ 0) |>.mp h)
  apply hne
  apply Site.ext
  intro m
  by_cases hm : m = σ 0
  · subst m
    have H := ((Equiv.sum_comp σ i).trans i.sum_eq).trans
      ((Equiv.sum_comp σ j).trans j.sum_eq).symm
    rw [Fin.sum_univ_four, Fin.sum_univ_four, hrest (σ 1) (σ.injective.ne (by decide)),
      hrest (σ 2) (σ.injective.ne (by decide)), hrest (σ 3) (σ.injective.ne (by decide))] at H
    omega
  exact hrest m hm

/-- A segment measured in the free coordinates, in units of the rotated
gradient. The test only requires the two endpoints. -/
structure Side (v : Point k → ℝ) (i j : Point k) (r : Fin 4) (w : ℝ) : Prop where
  pos : 0 < w
  src : ∀ m, i m ≤ i r
  dst : ∀ m, j m ≤ j r
  endpoints : ∃ (σ : Equiv.Perm (Fin 4)) (a b : Boundary),
    σ 0 = r ∧ a (σ 0) = 0 ∧ b (σ 0) = 0 ∧
    xy σ b - xy σ a = rot (grad σ i j) w ∧
    (∀ p, a ∈ cell v p ∧ b ∈ cell v p ↔ p = i ∨ p = j) ∧
    (∀ m, a m = 0 ∧ b m = 0 ↔ m = σ 0)

theorem Side.symm (h : Side v i j r w) : Side v j i r w := by
  obtain ⟨σ,a,b,hσ,ha,hb,he,hw,ho⟩ := h.endpoints
  refine ⟨h.pos, h.dst, h.src, σ,b,a,hσ,hb,ha,?_,?_,?_⟩
  · rw [← neg_sub, he]
    ext <;> simp only [rot, grad, delta, Prod.fst_neg, Prod.snd_neg] <;> ring
  · intro p
    rw [and_comm, hw p, or_comm]
  · intro m
    rw [and_comm, ho m]

private def bound (p : ℝ × ℝ) : ℝ := max (1 / |p.1|) (1 / |p.2|)

private theorem width_bound {σ : Equiv.Perm (Fin 4)} {p : ℝ × ℝ} {a b : Boundary}
    (hp : p ≠ 0) (hw : 0 < w) (he : xy σ b - xy σ a = rot p w) : w ≤ bound p := by
  have hb (m : Fin 4) : |b m - a m| ≤ 1 :=
    abs_le.mpr ⟨by linarith only [b.nonneg m, a.le_one m],
      by linarith only [a.nonneg m, b.le_one m]⟩
  by_cases h : p.1 = 0
  · have h' : p.2 ≠ 0 := fun h' => hp (Prod.ext h h')
    apply le_trans _ (le_max_right _ _)
    apply (le_div_iff₀ (abs_pos.mpr h')).mpr
    have hx : b (σ 1) - a (σ 1) = -w * p.2 := congrArg Prod.fst he
    simpa only [hx, abs_mul, abs_neg, abs_of_pos hw] using hb (σ 1)
  · apply le_trans _ (le_max_left _ _)
    apply (le_div_iff₀ (abs_pos.mpr h)).mpr
    have hx : b (σ 2) - a (σ 2) = w * p.1 := congrArg Prod.snd he
    simpa only [hx, abs_mul, abs_of_pos hw] using hb (σ 2)

theorem bounded (v : Point k → ℝ) (hne : i ≠ j) (r : Fin 4) :
    BddAbove {w | Side v i j r w} := by
  obtain ⟨τ,hτ⟩ := Finite.exists_max fun σ => bound (grad σ i j)
  refine ⟨bound (grad τ i j), fun w (h : Side v i j r w) => ?_⟩
  obtain ⟨σ,a,b,hσ,_,_,he,_⟩ := h.endpoints
  exact (width_bound (grad_ne σ hne (hσ.symm ▸ h.src) (hσ.symm ▸ h.dst)) h.pos he).trans (hτ σ)

private def allowed (v : Point k → ℝ) (i j : Point k) (t : Option (Fin 4)) (w : ℝ) : Prop :=
  match t with
  | some r => Side v i j r w
  | none => w = 1 ∧ ∃ σ : Equiv.Perm (Fin 4), σ • i = j

private theorem near_best {t : Option (Fin 4)} (hne : i ≠ j) (he : ∃ w, allowed v i j t w) :
    ∃ w, 0 < w ∧ allowed v i j t w ∧ ∀ u, allowed v i j t u → u ≤ 2 * w := by
  obtain ⟨u,hu⟩ := he
  cases t with
  | none =>
    change u = 1 ∧ _ at hu
    refine ⟨1, zero_lt_one, ⟨rfl, hu.2⟩, fun z hz => ?_⟩
    change z = 1 ∧ _ at hz
    rw [hz.1]
    norm_num
  | some r =>
    change Side v i j r u at hu
    let s := {z | Side v i j r z}
    have h : BddAbove s := bounded v hne r
    have hp := hu.pos.trans_le (le_csSup h (show u ∈ s from hu))
    obtain ⟨w,hw,hw'⟩ := exists_lt_of_lt_csSup (show s.Nonempty from ⟨u,hu⟩) (half_lt_self hp)
    refine ⟨w, (half_pos hp).trans hw', hw, fun z hz => ?_⟩
    exact (le_csSup h hz).trans (by linarith only [hw'])

abbrev Vertex (k : ℕ) := Fin (Fintype.card (Point k))

def site (k : ℕ) : Vertex k ≃ Point k := (Fintype.equivFin _).symm

/-- An unordered pair is represented in increasing order. The optional
coordinate records which facet contains the side, or a symmetry edge. -/
def Edge (v : Point k → ℝ) :=
  {e : Vertex k × Vertex k × Option (Fin 4) //
    e.1 < e.2.1 ∧ ∃ w, allowed v (site k e.1) (site k e.2.1) e.2.2 w}

instance (v : Point k → ℝ) : Fintype (Edge v) := by
  unfold Edge
  infer_instance

namespace Edge

variable (e : Edge v)

def src := e.val.1
def dst := e.val.2.1
def tag := e.val.2.2
theorem ordered : e.src < e.dst := e.property.1

private theorem best :
    ∃ w, 0 < w ∧ allowed v (site k e.src) (site k e.dst) e.tag w ∧
    ∀ u, allowed v (site k e.src) (site k e.dst) e.tag u → u ≤ 2 * w :=
  near_best ((site k).injective.ne e.ordered.ne) e.property.2

def width := Classical.choose e.best

theorem positive : 0 < e.width := (Classical.choose_spec e.best).1

private theorem spec : allowed v (site k e.src) (site k e.dst) e.tag e.width :=
  (Classical.choose_spec e.best).2.1

private theorem lower (u : ℝ)
    (h : allowed v (site k e.src) (site k e.dst) e.tag u) : u ≤ 2 * e.width :=
  (Classical.choose_spec e.best).2.2 u h

def face : Fin 4 := e.tag.getD 0
def live : Prop := e.tag = some e.face

theorem side (h : e.live) : Side v (site k e.src) (site k e.dst) e.face e.width := by
  have H := e.spec
  rw [show e.tag = some e.face from h] at H
  exact H

theorem seam (h : ¬e.live) :
    e.width = 1 ∧ ∃ σ : Equiv.Perm (Fin 4), σ • site k e.src = site k e.dst := by
  have ht : e.tag = none := by
    unfold live face at h
    cases hx : e.tag
    · rfl
    · simp [hx] at h
  have H := e.spec
  rw [ht] at H
  exact H

end Edge

private def enumeration (v : Point k → ℝ) : Σ m : ℕ, Fin m ≃ Edge v :=
  Classical.choice ⟨⟨_, (Fintype.equivFin (Edge v)).symm⟩⟩

def edges (v : Point k → ℝ) : Fin (enumeration v).1 ≃ Edge v :=
  (enumeration v).2

def graph (v : Point k → ℝ) : Energy.Graph where
  n := Fintype.card (Point k)
  m := (enumeration v).1
  src e := (edges v e).src
  dst e := (edges v e).dst
  w e := (edges v e).width
  positive e := (edges v e).positive

def label (v : Point k → ℝ) : Fin (graph v).n ≃ Point k := site k

def face (v : Point k → ℝ) (e : Fin (graph v).m) := (edges v e).face
def live (v : Point k → ℝ) (e : Fin (graph v).m) := (edges v e).live

theorem ordered (v : Point k → ℝ) (e : Fin (graph v).m) :
    (graph v).src e < (graph v).dst e := (edges v e).ordered

theorem edge_side (e : Fin (graph v).m) (he : live v e) :
    Side v (label v ((graph v).src e)) (label v ((graph v).dst e)) (face v e) ((graph v).w e) :=
  (edges v e).side he

theorem edge_seam (e : Fin (graph v).m) (he : ¬live v e) :
    (graph v).w e = 1 ∧ ∃ σ : Equiv.Perm (Fin 4),
      σ • label v ((graph v).src e) = label v ((graph v).dst e) :=
  (edges v e).seam he

theorem unique (e f : Fin (graph v).m) (he : live v e) (hf : live v f)
    (hface : face v e = face v f)
    (h : ((graph v).src f = (graph v).src e ∧ (graph v).dst f = (graph v).dst e) ∨
      ((graph v).src f = (graph v).dst e ∧ (graph v).dst f = (graph v).src e)) : e = f := by
  rcases h with ⟨hs,ht⟩ | ⟨hs,ht⟩
  · apply (edges v).injective
    apply Subtype.ext
    refine Prod.ext hs.symm (Prod.ext ht.symm ?_)
    exact (show (edges v e).tag = some (face v e) from he).trans
      ((congrArg some hface).trans (show (edges v f).tag = some (face v f) from hf).symm)
  · have h' := ordered v f
    rw [hs, ht] at h'
    exact (not_lt_of_ge (ordered v e).le h').elim

/-- The segment data needed by the cone argument are automatic for the
graph of a symmetric comparison with no empty cells. -/
def diagram (hv : Site.IsSymmetric v) (hc : ∀ i, (cell v i).Nonempty) :
    Sides (graph v) (label v) v where
  cells := hc
  live := live v
  face := face v
  src e he := (edge_side e he).src
  dst e he := (edge_side e he).dst
  distinct e _ := (ordered v e).ne
  unique := unique
  side e he := (edge_side e he).endpoints
  seam e he := by
    obtain ⟨_,σ,hσ⟩ := edge_seam e he
    rw [Energy.Graph.jump, difference, difference, ← hσ, weight_symmetric, hv, sub_self]

theorem sides (hv : Site.IsSymmetric v) (hc : ∀ i, (cell v i).Nonempty) :
    Nonempty (Sides (graph v) (label v) v) := ⟨diagram hv hc⟩

theorem stable [NeZero k] (hv : Site.IsSymmetric v) (hc : ∀ i, (cell v i).Nonempty) :
    (graph v).energy (difference v (label v)) ≤
      2 * ∑ i, difference v (label v) i * residual v (label v i) :=
  (diagram hv hc).stable (noTies_of_symmetric hv)

/-- An oriented graph edge can be used in either direction. -/
def Joins (v : Point k → ℝ) (e : Fin (graph v).m) (i j : Point k) : Prop :=
  (label v ((graph v).src e) = i ∧ label v ((graph v).dst e) = j) ∨
  (label v ((graph v).src e) = j ∧ label v ((graph v).dst e) = i)

private theorem allowed_coverage {t : Option (Fin 4)} (hne : i ≠ j)
    (h : allowed v i j t w) (h' : allowed v j i t w) :
    ∃ e : Fin (graph v).m, Joins v e i j ∧ (edges v e).tag = t ∧ w ≤ 2 * (graph v).w e := by
  obtain ⟨a,rfl⟩ := (site k).surjective i
  obtain ⟨b,rfl⟩ := (site k).surjective j
  suffices ∃ E : Edge v, ((E.src = a ∧ E.dst = b) ∨ (E.src = b ∧ E.dst = a)) ∧
      E.tag = t ∧ w ≤ 2 * E.width by
    obtain ⟨E,hE,hT,hW⟩ := this
    obtain ⟨e,rfl⟩ := (edges v).surjective E
    exact ⟨e, Or.imp (And.imp (congrArg (site k)) (congrArg (site k)))
      (And.imp (congrArg (site k)) (congrArg (site k))) hE,hT,hW⟩
  rcases lt_or_gt_of_ne (show a ≠ b from fun h => hne (congrArg (site k) h)) with hab|hab
  · let E : Edge v := ⟨(a,b,t),hab,w,h⟩
    exact ⟨E,Or.inl ⟨rfl,rfl⟩,rfl,E.lower w h⟩
  · let E : Edge v := ⟨(b,a,t),hab,w,h'⟩
    exact ⟨E,Or.inr ⟨rfl,rfl⟩,rfl,E.lower w h'⟩

/-- Every valid side occurs with at least half its weight, including
segments arising from a different choice of coordinates on that facet. -/
theorem covers (hne : i ≠ j) (h : Side v i j r w) :
    ∃ e : Fin (graph v).m, Joins v e i j ∧ live v e ∧ face v e = r ∧ w ≤ 2 * (graph v).w e := by
  obtain ⟨e,hj,ht,hw⟩ := allowed_coverage (v := v) (t := some r) (w := w) hne h h.symm
  have hf : face v e = r := by simp [face, Edge.face, ht]
  exact ⟨e,hj,ht.trans (congrArg some hf.symm),hf,hw⟩

theorem seam_covers (v : Point k → ℝ) (hne : i ≠ j) {σ : Equiv.Perm (Fin 4)}
    (h : σ • i = j) :
    ∃ e : Fin (graph v).m, Joins v e i j ∧ ¬live v e ∧ (graph v).w e = 1 := by
  have h' : σ⁻¹ • j = i := by rw [← h, inv_smul_smul]
  obtain ⟨e,hj,ht,_⟩ := allowed_coverage (v := v) (t := none) (w := 1) hne
    ⟨rfl,σ,h⟩ ⟨rfl,σ⁻¹,h'⟩
  have he : ¬live v e := by simp [live, Edge.live, ht]
  exact ⟨e,hj,he,(edge_seam e he).1⟩


variable {a b : Boundary}

private theorem co_max [NeZero k] (hv : Site.IsSymmetric v)
    (hw : a ∈ cell v i ∧ b ∈ cell v i)
    (ho : ∀ m, a m = 0 ∧ b m = 0 ↔ m = r) (m : Fin 4) : i m ≤ i r := by
  have hv' : Site.IsSymmetric (fun p => v p * k) := fun σ p =>
    congrArg (· * (k : ℝ)) (hv σ p)
  have H (x : Boundary) (hx : x ∈ cell v i) (hz : x r = 0) (hn : x m ≠ 0) : i m ≤ i r := by
    rw [cell_scale] at hx
    have h := hv'.mul_sub_nonpos hx m r
    rw [hz,sub_zero] at h
    exact Nat.cast_le.mp (sub_nonpos.mp (nonpos_of_mul_nonpos_left h
      ((x.nonneg m).lt_of_ne hn.symm)))
  obtain ⟨ha,hb⟩ := (ho r).mpr rfl
  by_cases ham : a m = 0
  · by_cases hbm : b m = 0
    · exact le_of_eq (congrArg (fun p => i p) ((ho m).mp ⟨ham,hbm⟩))
    exact H b hw.2 hb hbm
  exact H a hw.1 ha ham

private theorem perp {p q : ℝ × ℝ} (hp : p ≠ 0)
    (h : p.1*q.1 + p.2*q.2 = 0) : ∃ t, q = rot p t := by
  by_cases hx : p.1 = 0
  · have hy : p.2 ≠ 0 := fun hy => hp (Prod.ext hx hy)
    rw [hx, zero_mul, zero_add] at h
    have hq := (mul_eq_zero.mp h).resolve_left hy
    exact ⟨-q.1 / p.2, Prod.ext (by simp [rot, neg_div, hy]) (by simp [rot,hx,hq])⟩
  · refine ⟨q.2 / p.1, Prod.ext ?_ (by simp [rot,hx])⟩
    simp only [rot]
    field_simp
    linarith only [h]

private theorem chart_ne (σ : Equiv.Perm (Fin 4)) (ha : a (σ 0) = 0)
    (hb : b (σ 0) = 0) (hne : a ≠ b) : xy σ b - xy σ a ≠ 0 := by
  intro h
  have hx : b (σ 1) = a (σ 1) := congrArg Prod.fst (sub_eq_zero.mp h)
  have hy : b (σ 2) = a (σ 2) := congrArg Prod.snd (sub_eq_zero.mp h)
  have ha' := (Equiv.sum_comp σ a).trans a.sum_eq_one
  have hb' := (Equiv.sum_comp σ b).trans b.sum_eq_one
  rw [Fin.sum_univ_four, ha] at ha'
  rw [Fin.sum_univ_four, hb, hx, hy] at hb'
  apply hne
  ext m
  obtain ⟨m,rfl⟩ := σ.surjective m
  fin_cases m
  · exact ha.trans hb.symm
  · exact hx.symm
  · exact hy.symm
  · simpa using (show a (σ 3) = b (σ 3) by linarith only [ha',hb'])

private theorem slope {σ : Equiv.Perm (Fin 4)}
    (ha : a (σ 0) = 0) (hb : b (σ 0) = 0)
    (hwi : a ∈ cell v i ∧ b ∈ cell v i) (hwj : a ∈ cell v j ∧ b ∈ cell v j) :
    (grad σ i j).1 * (xy σ b - xy σ a).1 +
    (grad σ i j).2 * (xy σ b - xy σ a).2 = 0 := by
  simp only [Prod.fst_sub,Prod.snd_sub]
  linarith only [price σ i j a ha,price σ i j b hb,
    (Ucomp_cell v i a).mp hwi.1,(Ucomp_cell v i b).mp hwi.2,
    (Ucomp_cell v j a).mp hwj.1,(Ucomp_cell v j b).mp hwj.2]

/-- For a symmetric comparison it suffices to supply two distinct points.
The active labels and zero coordinates must persist jointly only for the
specified pair and facet. The perpendicularity and orientation are automatic. -/
theorem side_of_endpoints [NeZero k] (hv : Site.IsSymmetric v) (hne : i ≠ j)
    (hab : a ≠ b) (σ : Equiv.Perm (Fin 4))
    (hw : ∀ p, a ∈ cell v p ∧ b ∈ cell v p ↔ p = i ∨ p = j)
    (ho : ∀ m, a m = 0 ∧ b m = 0 ↔ m = σ 0) :
    ∃ w, Side v i j (σ 0) w ∧
      (xy σ b - xy σ a = rot (grad σ i j) w ∨
       xy σ a - xy σ b = rot (grad σ i j) w) := by
  obtain ⟨ha,hb⟩ := (ho (σ 0)).mpr rfl
  have hwi := (hw i).mpr (Or.inl rfl)
  have hwj := (hw j).mpr (Or.inr rfl)
  have hi := co_max hv hwi ho
  have hj := co_max hv hwj ho
  obtain ⟨t,ht⟩ := perp (grad_ne σ hne hi hj) (slope ha hb hwi hwj)
  rcases lt_trichotomy 0 t with h | h | h
  · exact ⟨t,⟨h,hi,hj,σ,a,b,rfl,ha,hb,ht,hw,ho⟩,Or.inl ht⟩
  · rw [← h] at ht
    exact (chart_ne σ ha hb hab (ht.trans (by ext <;> simp [rot]))).elim
  · have ht' : xy σ a - xy σ b = rot (grad σ i j) (-t) := by
      rw [← neg_sub,ht]
      ext <;> simp [rot]
    refine ⟨-t,⟨neg_pos.mpr h,hi,hj,σ,b,a,rfl,hb,ha,ht',?_,?_⟩,Or.inr ht'⟩
    · intro p
      rw [and_comm,hw]
    · intro m
      rw [and_comm,ho]

theorem covers_endpoints [NeZero k] (hv : Site.IsSymmetric v) (hne : i ≠ j)
    (hab : a ≠ b) (σ : Equiv.Perm (Fin 4))
    (hw : ∀ p, a ∈ cell v p ∧ b ∈ cell v p ↔ p = i ∨ p = j)
    (ho : ∀ m, a m = 0 ∧ b m = 0 ↔ m = σ 0) :
    ∃ e : Fin (graph v).m, Joins v e i j ∧ live v e ∧ face v e = σ 0 ∧
      ∃ w : ℝ, 0 < w ∧ w ≤ 2 * (graph v).w e ∧
      (xy σ b - xy σ a = rot (grad σ i j) w ∨
       xy σ a - xy σ b = rot (grad σ i j) w) := by
  obtain ⟨w,hs,hd⟩ := side_of_endpoints hv hne hab σ hw ho
  obtain ⟨e,hj,hl,hf,h⟩ := covers hne hs
  exact ⟨e,hj,hl,hf,w,hs.pos,h,hd⟩

theorem joins_ne {e : Fin (graph v).m} (h : Joins v e i j) : i ≠ j := by
  intro hij
  have hn := (label v).injective.ne (ordered v e).ne
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact hn (h₁.trans (hij.trans h₂.symm))
  · exact hn (h₁.trans (hij.symm.trans h₂.symm))

theorem joins_unique {e f : Fin (graph v).m} (he : live v e) (hf : live v f)
    (hr : face v e = face v f) (h : Joins v e i j) (h' : Joins v f i j) : e = f := by
  apply unique e f he hf hr
  rcases h with ⟨hi,hj⟩|⟨hj,hi⟩ <;> rcases h' with ⟨hi',hj'⟩|⟨hj',hi'⟩
  · exact Or.inl ⟨(label v).injective (hi'.trans hi.symm),
      (label v).injective (hj'.trans hj.symm)⟩
  · exact Or.inr ⟨(label v).injective (hj'.trans hj.symm),
      (label v).injective (hi'.trans hi.symm)⟩
  · exact Or.inr ⟨(label v).injective (hi'.trans hi.symm),
      (label v).injective (hj'.trans hj.symm)⟩
  · exact Or.inl ⟨(label v).injective (hj'.trans hj.symm),
      (label v).injective (hi'.trans hi.symm)⟩

/-- Length bounds in the free coordinates for *any* subsegment certified
by endpoint tests. Neither endpoint has to be the one chosen in the graph. -/
theorem extent [NeZero k] (hv : Site.IsSymmetric v) {e : Fin (graph v).m}
    (he : live v e) (hj : Joins v e i j) (σ : Equiv.Perm (Fin 4)) (hf : face v e = σ 0)
    (hw : ∀ p, a ∈ cell v p ∧ b ∈ cell v p ↔ p = i ∨ p = j)
    (ho : ∀ m, a m = 0 ∧ b m = 0 ↔ m = σ 0) :
    |a (σ 1) - b (σ 1)| ≤ 2 * |(grad σ i j).2| * (graph v).w e ∧
    |a (σ 2) - b (σ 2)| ≤ 2 * |(grad σ i j).1| * (graph v).w e := by
  by_cases hab : a = b
  · rw [hab, sub_self, sub_self, abs_zero]
    have hp := (graph v).positive e
    constructor <;> positivity
  obtain ⟨f,hj',he',hf',w,hw',hw'',hs⟩ := covers_endpoints hv (joins_ne hj) hab σ hw ho
  obtain rfl := joins_unique he he' (hf.trans hf'.symm) hj hj'
  have hxy : |a (σ 1) - b (σ 1)| = w * |(grad σ i j).2| ∧
      |a (σ 2) - b (σ 2)| = w * |(grad σ i j).1| := by
    rcases hs with hs|hs
    · rw [abs_sub_comm, abs_sub_comm (a (σ 2))]
      have hx : b (σ 1) - a (σ 1) = -w * (grad σ i j).2 := congrArg Prod.fst hs
      have hy : b (σ 2) - a (σ 2) = w * (grad σ i j).1 := congrArg Prod.snd hs
      rw [hx,hy,abs_mul,abs_mul,abs_neg,abs_of_pos hw']
      exact ⟨rfl,rfl⟩
    · have hx : a (σ 1) - b (σ 1) = -w * (grad σ i j).2 := congrArg Prod.fst hs
      have hy : a (σ 2) - b (σ 2) = w * (grad σ i j).1 := congrArg Prod.snd hs
      rw [hx,hy,abs_mul,abs_mul,abs_neg,abs_of_pos hw']
      exact ⟨rfl,rfl⟩
  rw [hxy.1,hxy.2]
  constructor
  · exact (mul_le_mul_of_nonneg_right hw'' (abs_nonneg _)).trans_eq (by ring)
  · exact (mul_le_mul_of_nonneg_right hw'' (abs_nonneg _)).trans_eq (by ring)

/-- Conductance for a horizontal or general segment, as required for
the angular probe, from inequalities on the two gradient components. -/
theorem conductance [NeZero k] (hv : Site.IsSymmetric v) {e : Fin (graph v).m}
    (he : live v e) (hj : Joins v e i j) (σ : Equiv.Perm (Fin 4)) (hf : face v e = σ 0)
    (hw : ∀ p, a ∈ cell v p ∧ b ∈ cell v p ↔ p = i ∨ p = j)
    (ho : ∀ m, a m = 0 ∧ b m = 0 ↔ m = σ 0)
    {R H : ℝ} (hR : 0 ≤ R)
    (hgrad : ((grad σ i j).1 = 0 ∧ 2 * |(grad σ i j).2| ≤ H) ∨
      R * (2 * |(grad σ i j).2| + 2 * |(grad σ i j).1|) ≤ H) :
    (a (σ 2) = b (σ 2) ∧ |a (σ 1) - b (σ 1)| ≤ H * (graph v).w e) ∨
    R * (|a (σ 1) - b (σ 1)| + |a (σ 2) - b (σ 2)|) ≤ H * (graph v).w e := by
  obtain ⟨hx,hy⟩ := extent hv he hj σ hf hw ho
  have hp := (graph v).positive e
  rcases hgrad with ⟨hg,hg'⟩|hg
  · refine Or.inl ⟨?_,hx.trans (mul_le_mul_of_nonneg_right hg' hp.le)⟩
    rw [hg, abs_zero, mul_zero, zero_mul] at hy
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hy (abs_nonneg _)))
  · apply Or.inr
    refine (mul_le_mul_of_nonneg_left (add_le_add hx hy) hR).trans ?_
    rw [← add_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hg hp.le

end K3.Canonical

