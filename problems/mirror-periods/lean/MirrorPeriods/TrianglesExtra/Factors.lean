module

public import MirrorPeriods.TrianglesExtra.Edges

/-!
# Factoring a mutable product into normalized strict paths
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Triangles.ZM

/-- A normalized monomial times finitely many prime strict transforms. -/
inductive Pieces : LP → Prop
  | base (u : V) : Pieces (mon u)
  | adjoin {f g : LP} (hf : StrictPath f) (hg : Pieces g) : Pieces (f*g)

variable {n m u v : V} {f g : LP} {a b i j : ℤ} {h : LP} {p c d : ℤ} {q t : ℤ}

theorem StrictPath.unit_factor (hf : StrictPath f) (hg : StrictPath (f*g)) :
    ∃ u, g = mon u := by
  have hu := (hg.prime.irreducible.isUnit_or_isUnit rfl).resolve_left hf.prime.not_isUnit
  obtain ⟨k,hk⟩ := hf.regular _ prim_ex
  obtain ⟨l,hl⟩ := hg.regular _ prim_ex
  have he := hl.order prim_ex
  rw [face_mul _ hf.ne hu.ne_zero, (level_of_width (width_unit _ hu)).face_eq,
    ord_mul prim_ex (face_ne _ hf.ne) hu.ne_zero, ord_unit _ hu, hk.order prim_ex] at he
  have hkl : k = l := by omega
  subst l
  obtain ⟨u,hx⟩ := hk
  obtain ⟨v,hy⟩ := hl
  rw [face_mul _ hf.ne hu.ne_zero, (level_of_width (width_unit _ hu)).face_eq,hx,mul_comm _ g,
    ← mul_assoc] at hy
  have hz := mul_right_cancel₀ (pow_ne_zero k (bin_ne ex)) hy
  refine ⟨v-u,?_⟩
  apply mul_right_cancel₀ (mon_ne u)
  rw [hz,mon_mul,sub_add_cancel]

theorem Pieces.one : Pieces 1 := by
  simpa using base 0

theorem StrictPath.pieces (hf : StrictPath f) : Pieces f := by
  simpa using Pieces.adjoin hf Pieces.one

theorem Pieces.ne (hf : Pieces f) : f ≠ 0 := by
  induction hf
  · exact mon_ne _
  case adjoin hp _ ih => exact mul_ne_zero hp.ne ih

theorem Pieces.translate (hf : Pieces f) (u : V) : Pieces (mon u * f) := by
  induction hf
  · rw [mon_mul]; exact base _
  case adjoin hp _ ih => rw [mul_left_comm]; exact adjoin hp ih

theorem Pieces.mul (hf : Pieces f) (hg : Pieces g) : Pieces (f*g) := by
  induction hf
  · exact hg.translate _
  case adjoin hp _ ih => rw [mul_assoc]; exact adjoin hp ih

theorem Pieces.pow (hf : Pieces f) (k : ℕ) : Pieces (f^k) := by
  induction k
  · rw [pow_zero]; exact Pieces.one
  case succ ih => rw [pow_succ]; exact ih.mul hf

theorem Pieces.basis (hf : Pieces f) (e : V ≃+ V) : Pieces (change e f) := by
  induction hf
  · rw [change_mon]; exact Pieces.base _
  case adjoin hp _ ih => rw [map_mul]; exact adjoin (hp.linear _) ih

theorem Pieces.remove (hf : Pieces f) (hh : StrictPath h) (he : f = h*g) : Pieces g := by
  induction hf generalizing g
  case base u =>
    exfalso
    apply hh.prime.not_isUnit
    exact isUnit_iff_dvd_one.mpr (dvd_trans ⟨_,he⟩ (mon_unit u).dvd)
  case adjoin x y hx hy ih =>
    rcases hh.prime.dvd_or_dvd (show h ∣ x*y from ⟨_,he⟩) with h₁|h₂
    · obtain ⟨z,rfl⟩ := h₁
      obtain ⟨u,rfl⟩ := hh.unit_factor hx
      rw [mul_assoc] at he
      rw [← mul_left_cancel₀ hh.ne he]; exact hy.translate u
    obtain ⟨z,hz⟩ := h₂
    have hi := ih hz
    rw [hz,mul_left_comm] at he
    rw [← mul_left_cancel₀ hh.ne he]; exact adjoin hx hi

theorem Pieces.quotient (hf : Pieces f) (hfg : Pieces (f*g)) : Pieces g := by
  induction hf
  case base u =>
    have h := hfg.translate (-u)
    simpa [← mul_assoc] using h
  case adjoin hp _ ih =>
    rw [mul_assoc] at hfg
    exact ih (hfg.remove hp rfl)

theorem move_mon_const (n u : V) (p : ℤ) : Move n (-(p*height n u)) p (mon u) (mon u) := by
  apply (level_mon n u).move
  rw [neg_add_cancel]
  exact Scale.refl _ _

theorem mon_independent (hn : Prim n) (u : V) : ¬bin n ∣ mon u := by
  intro h
  exact not_unit hn (isUnit_iff_dvd_one.mpr (dvd_trans h (mon_unit u).dvd))

theorem StrictPath.target (hf : StrictPath f) (hn : Prim n) (p : ℤ) :
    ∃ c g, Move n c p f g ∧ ¬bin n ∣ g ∧ Pieces g := by
  by_cases hd : bin n ∣ f
  · obtain ⟨u,hu⟩ := hf.strip_of_dvd hn hd
    rw [hu,pow_one]
    have he := (move_mon_const n u p).mul (bin_level_move n p)
    rw [mul_one] at he
    exact ⟨_,_,he,mon_independent hn _,Pieces.base _⟩
  obtain ⟨c,g,h,hg⟩ := strict_exists hn hf.ne p
  exact ⟨_,_,h,hg,(hf.move hn h hd hg).pieces⟩

theorem Pieces.target (hf : Pieces f) (hn : Prim n) (p : ℤ) :
    ∃ c g, Move n c p f g ∧ ¬bin n ∣ g ∧ Pieces g := by
  induction hf
  case base u => exact ⟨_,_,move_mon_const n u p,mon_independent hn _,Pieces.base _⟩
  case adjoin hp _ ih =>
    obtain ⟨_,_,hx,dx,px⟩ := hp.target hn p
    obtain ⟨_,_,hy,dy,py⟩ := ih
    refine ⟨_,_,hx.mul hy,?_,px.mul py⟩
    exact fun he => dy (((prime_bin hn).dvd_or_dvd he).resolve_left dx)

theorem Pieces.move (hf : Pieces f) (hn : Prim n) (h : Move n c p f g) : Pieces g := by
  obtain ⟨_,_,hh,hd,hs⟩ := hf.target hn p
  obtain ⟨k,hg⟩ := Move.factors hn hf.ne h hh hd
  rw [hg]
  exact ((StrictPath.start hn).pieces.pow _).mul hs

theorem Pieces.unit (hf : Pieces f) (hu : IsUnit f) : ∃ u, f = mon u := by
  cases hf
  case base u => exact ⟨_,rfl⟩
  case adjoin hp _ =>
    exfalso
    exact hp.prime.not_isUnit (isUnit_iff_dvd_one.mpr (dvd_trans (dvd_mul_right _ _) hu.dvd))

theorem Pieces.path (hf : Pieces f) (hi : Irreducible f) : StrictPath f := by
  cases hf
  case base u => exact (hi.not_isUnit (mon_unit _)).elim
  case adjoin hp hx =>
    obtain ⟨u,hu⟩ := hx.unit ((hi.isUnit_or_isUnit rfl).resolve_left hp.prime.not_isUnit)
    rw [hu,mul_comm]; exact hp.translate u

end MirrorPeriods.Triangles.ZM
