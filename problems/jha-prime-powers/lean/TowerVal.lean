import PPEntries
import Four.TowerExtra
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

/-! Valuations of the normalized factorial rows at each prime power. -/
namespace Four.Tower
namespace Orders
variable {p : ℕ} [hp : Fact p.Prime]

private theorem vnat (n : ℕ) : padicValRat p n = n.factorization p := by
  rw [padicValRat.of_nat, Nat.factorization_def n hp.out]

private theorem vpow (r : ℕ) : padicValRat p ((p:ℚ)^r) = r := by
  rw [padicValRat.pow (Nat.cast_ne_zero.mpr hp.out.ne_zero), padicValRat.self hp.out.one_lt, mul_one]

private theorem vsmall {n : ℕ} (hn : 0 < n) (hnp : n < p) :
    padicValRat p n = 0 := by
  rw [vnat, Nat.factorization_eq_zero_of_not_dvd (fun h => hnp.not_ge (Nat.le_of_dvd hn h))]
  simp

private theorem vbelow {r n : ℕ} (hn : 0 < n) (hnp : n < p^r) :
    padicValRat p n < r := by
  rw [vnat, Nat.cast_lt]
  by_contra! h
  have hd := (hp.out.pow_dvd_iff_le_factorization hn.ne').mpr h
  exact hnp.not_ge (Nat.le_of_dvd hn hd)

private theorem two_order (h5 : 5 < p) : padicValRat p 2 = 0 := by
  exact_mod_cast (vsmall (p:=p) (n:=2) (by decide) (by omega))

private theorem add_low {q t : ℚ} (hq : q ≠ 0) (ht : t ≠ 0)
    (h : padicValRat p q < padicValRat p t) :
    q+t ≠ 0 ∧ padicValRat p (q+t) = padicValRat p q := by
  have hne : q+t ≠ 0 := by
    intro he
    have h' : q = -t := by linarith
    rw [h', padicValRat.neg] at h
    omega
  exact ⟨hne, padicValRat.add_eq_of_lt hne hq ht h⟩

/-- Shifting a rational by a unit times p^r preserves its order below r. -/
private theorem shifted {q t : ℚ} {r : ℕ} (hq : q ≠ 0) (ht : t ≠ 0)
    (hv : padicValRat p q < r) (hv' : padicValRat p t = 0) :
    q + t * (p:ℚ)^r ≠ 0 ∧ padicValRat p (q + t * (p:ℚ)^r) = padicValRat p q := by
  have hn : (p:ℚ)^r ≠ 0 := pow_ne_zero r (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  apply add_low hq (mul_ne_zero ht hn)
  rwa [padicValRat.mul ht hn, hv', zero_add, vpow]

theorem a_order (h5 : 5 < p) (s : ℕ) : padicValRat p (a s) = carries p s := by
  have h : ((2*s).choose s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hf : padicValRat p (1/4) = 0 := by
    rw [padicValRat.div (by norm_num) (by norm_num), padicValRat.one]
    have hc := vsmall (p:=p) (n:=4) (by decide) (by omega)
    norm_num at hc
    omega
  rw [a_eq, bin, padicValRat.mul h (pow_ne_zero _ (by norm_num)),
    padicValRat.pow (by norm_num), hf, mul_zero, add_zero, vnat, two_mul, carries]

private theorem a_ne (s : ℕ) : a s ≠ 0 := by
  rw [a_eq, bin]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne') (pow_ne_zero _ (by norm_num))

private theorem carry_step (h5 : 5 < p) (s : ℕ) :
    (carries p (s+1):ℤ) + padicValRat p (s+1:ℕ) =
      carries p s + padicValRat p (2*s+1:ℕ) := by
  have q : a (s+1) * ((s+1:ℕ):ℚ) * 2 = a s * ((2*s+1:ℕ):ℚ) := by
    rw [a, half_step, Nat.cast_succ]
    unfold a h
    have e := invFac_step s
    push_cast
    linear_combination 2*((s:ℚ)+1/2)*halfPoch s*e
  apply_fun padicValRat p at q
  rw [padicValRat.mul (mul_ne_zero (a_ne _) (by positivity)) (by norm_num),
    padicValRat.mul (a_ne _) (by positivity), padicValRat.mul (a_ne _) (by positivity),
    two_order h5, add_zero, a_order h5, a_order h5] at q
  exact q


private def cut (p r : ℕ) (q : ℚ) : ℤ := if q = 0 then r else padicValRat p q

private theorem shifted_cut {q t : ℚ} {r : ℕ} (ht : t ≠ 0)
    (hv : q ≠ 0 → padicValRat p q < r) (hu : padicValRat p t = 0) :
    q + t*(p:ℚ)^r ≠ 0 ∧ padicValRat p (q+t*(p:ℚ)^r) = cut p r q := by
  by_cases hq : q = 0
  · subst q
    have hn : (p:ℚ)^r ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    simp [cut, ht, hn, padicValRat.mul ht hn, hu, vpow]
  · simpa [cut, hq] using shifted hq ht (hv hq) hu

def UnitAt (p : ℕ) (t : ℚ) := t ≠ 0 ∧ padicValRat p t = 0

private theorem halve_unit (h5 : 5 < p) {t : ℚ} (ht : UnitAt p t) : UnitAt p (t/2) :=
  ⟨div_ne_zero ht.1 (by norm_num), by rw [padicValRat.div ht.1 (by norm_num), ht.2, two_order h5, sub_zero]⟩

private theorem adj_order {r : ℕ} {z α β e f g A B : ℚ} (h5 : 5 < p)
    (ha : UnitAt p α) (hb : UnitAt p β) (he : UnitAt p e) (hf : UnitAt p f) (hg : UnitAt p g)
    (ha' : A ≠ 0) (hb' : B ≠ 0)
    (h₁ : z ≠ 0 → padicValRat p z < r)
    (h₂ : z+h ≠ 0 → padicValRat p (z+h) < r)
    (h₃ : z+1 ≠ 0 → padicValRat p (z+1) < r)
    (relation : adjacent ((p:ℚ)^r) z α β e f g A B) :
    padicValRat p B - padicValRat p A =
      cut p r z + 2*cut p r (z+h) - 3*cut p r (z+1) := by
  have hβ : UnitAt p (-β) := ⟨neg_ne_zero.mpr hb.1, by rw [padicValRat.neg, hb.2]⟩
  have A₁ := shifted_cut (r:=r) (halve_unit h5 ha).1 h₁ (halve_unit h5 ha).2
  have A₂ := shifted_cut (r:=r) (halve_unit h5 hβ).1 h₂ (halve_unit h5 hβ).2
  have B₁ := shifted_cut (r:=r) (halve_unit h5 he).1 h₃ (halve_unit h5 he).2
  have B₂ := shifted_cut (r:=r) (halve_unit h5 hf).1 h₃ (halve_unit h5 hf).2
  have B₃ := shifted_cut (r:=r) (halve_unit h5 hg).1 h₃ (halve_unit h5 hg).2
  unfold adjacent at relation
  rw [show α*(p:ℚ)^r/2 = α/2*(p:ℚ)^r by ring,
    show z+h-β*(p:ℚ)^r/2 = z+h+((-β)/2)*(p:ℚ)^r by ring,
    show e*(p:ℚ)^r/2=e/2*(p:ℚ)^r by ring, show f*(p:ℚ)^r/2=f/2*(p:ℚ)^r by ring,
    show g*(p:ℚ)^r/2=g/2*(p:ℚ)^r by ring] at relation
  apply_fun padicValRat p at relation
  rw [padicValRat.mul hb' (mul_ne_zero (mul_ne_zero B₁.1 B₂.1) B₃.1),
    padicValRat.mul (mul_ne_zero B₁.1 B₂.1) B₃.1, padicValRat.mul B₁.1 B₂.1,
    padicValRat.mul ha' (mul_ne_zero A₁.1 (pow_ne_zero _ A₂.1)),
    padicValRat.mul A₁.1 (pow_ne_zero _ A₂.1), padicValRat.pow A₂.1,
    A₁.2, A₂.2, B₁.2, B₂.2, B₃.2] at relation
  omega

omit hp in
private lemma cut_neg (q : ℚ) (r : ℕ) : cut p r (-q) = cut p r q := by
  simp [cut]

private theorem half_shift (h5 : 5 < p) (s : ℕ) :
    padicValRat p ((s:ℚ)+h) = padicValRat p ((2*s+1:ℕ):ℚ) := by
  have eqn : (s:ℚ)+h = ((2*s+1:ℕ):ℚ)/2 := by unfold h; push_cast; ring
  rw [eqn, padicValRat.div (by positivity) (by norm_num), two_order h5, sub_zero]


private theorem pair_step {r s : ℕ} (h5 : 5 < p) (hlt : 2*(s+1) < p^r)
    {α β e f g A B C D : ℚ}
    (ha : UnitAt p α) (hb : UnitAt p β) (he : UnitAt p e) (hf : UnitAt p f) (hg : UnitAt p g)
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0)
    (rp : adjacent ((p:ℚ)^r) s α β e f g A B)
    (rn : adjacent ((p:ℚ)^r) (-((s+1:ℕ):ℚ)) α β e f g D C) :
    padicValRat p B - padicValRat p A =
      cut p r s + 2*padicValRat p (2*s+1:ℕ) - 3*padicValRat p (s+1:ℕ) ∧
    padicValRat p D - padicValRat p C =
      3*cut p r s - 2*padicValRat p (2*s+1:ℕ) - padicValRat p (s+1:ℕ) := by
  have hs : (s:ℚ) ≠ 0 → padicValRat p s < r :=
    fun h => vbelow (Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp h)) (by omega)
  have hs' : padicValRat p (s+1:ℕ) < r := vbelow (by omega) (by omega)
  have hh : padicValRat p ((s:ℚ)+h) < r := by rw [half_shift h5]; exact vbelow (by omega) (by omega)
  have hh' : (s:ℚ)+h ≠ 0 := by unfold h; positivity
  have hneg : -((s+1:ℕ):ℚ)+h = -((s:ℚ)+h) := by unfold h; push_cast; ring
  have hn1 : -((s+1:ℕ):ℚ)+1 = -(s:ℚ) := by push_cast; ring
  have q := adj_order h5 ha hb he hf hg hA hB hs (fun _ => hh)
    (fun _ => by simpa using hs') rp
  have z := adj_order h5 ha hb he hf hg hD hC (fun _ => by simpa only [padicValRat.neg] using hs')
    (fun _ => by simpa only [hneg, padicValRat.neg] using hh)
    (fun h => by rw [hn1, padicValRat.neg]; apply hs; simpa [hn1] using h) rn
  rw [hneg, hn1, cut_neg, cut_neg, cut_neg] at z
  have hch : cut p r ((s:ℚ)+h) = padicValRat p (2*s+1:ℕ) := by
    rw [cut, if_neg hh', half_shift h5]
  have hcs : cut p r ((s+1:ℕ):ℚ) = padicValRat p (s+1:ℕ) := by rw [cut, if_neg (by positivity)]
  rw [← Nat.cast_succ, hcs, hch] at q
  rw [hcs, hch] at z
  exact ⟨q, by omega⟩


open Centered

omit hp in
private theorem center_adj {r m k : ℕ} (j : Kind) (hlen : p^r = 2*m+1)
    (hk : k < 2*m) :
    adjacent ((p:ℚ)^r) ((k:ℚ)-m) (alpha j) (beta j) (e₁ j) (e₂ j) (e₂ j)
      (entry j m k) (entry j m (k+1)) := by
  have hN : (p:ℚ)^r = 2*(m:ℚ)+1 := by exact_mod_cast hlen
  have hH : (p:ℚ)^r/2 = height m := by unfold height; linarith
  have he := entry_step j m k hk
  unfold num den at he
  rw [← hH] at he
  unfold adjacent
  linear_combination he

private theorem units (h5 : 5 < p) (j : Kind) :
    UnitAt p (alpha j) ∧ UnitAt p (beta j) ∧ UnitAt p (e₁ j) ∧ UnitAt p (e₂ j) := by
  have h₁ : padicValRat p (1:ℚ) = 0 := padicValRat.one
  have h₃ : padicValRat p (3:ℚ) = 0 := by exact_mod_cast (vsmall (p:=p) (n:=3) (by decide) (by omega))
  have h₅ : padicValRat p (5:ℚ) = 0 := by exact_mod_cast (vsmall (p:=p) (n:=5) (by decide) (by omega))
  cases j <;> norm_num [alpha,beta,e₁,e₂,UnitAt,h₃,h₅]

private theorem centered_all (j : Kind) {r m : ℕ} (h5 : 5 < p) (hlen : p^r = 2*m+1)
    (s : ℕ) (hle : s ≤ m) :
    padicValRat p (entry j m (m+s)) - padicValRat p (entry j m m) =
      r-cut p r s+2*(carries p s : ℤ) ∧
    padicValRat p (entry j m (m-s)) - padicValRat p (entry j m m) =
      3*(r-cut p r s)-2*(carries p s : ℤ) := by
  induction s with
  | zero => simp [cut,carries]
  | succ s ih =>
    obtain ⟨hA,hB⟩ := ih (by omega)
    have pos := center_adj (p:=p) j hlen (k:=m+s) (by omega)
    rw [Nat.cast_add, add_sub_cancel_left] at pos
    have neg := center_adj (p:=p) j hlen (k:=m-(s+1)) (by omega)
    rw [show m-(s+1)+1=m-s by omega, Nat.cast_sub hle] at neg
    rw [show (m:ℚ)-((s+1:ℕ):ℚ)-m = -((s+1:ℕ):ℚ) by ring] at neg
    obtain ⟨ha,hb,he,hf⟩ := units h5 j
    obtain ⟨hc,hd⟩ := pair_step h5 (r:=r) (s:=s) (by omega) ha hb he hf hf
      (entry_ne _ _ _ (by omega)) (entry_ne _ _ _ (by omega)) (entry_ne _ _ _ (by omega))
      (entry_ne _ _ _ (by omega)) pos neg
    have step := carry_step h5 s
    have hcut : cut p r ((s+1:ℕ):ℚ) = padicValRat p (s+1:ℕ) := by rw [cut, if_neg (by positivity)]
    change padicValRat p (entry j m (m+s+1)) - _ = (r:ℤ)-cut p r ((s+1:ℕ):ℚ)+2*(carries p (s+1):ℤ) ∧ padicValRat p (entry j m (m-(s+1))) - _ = 3*((r:ℤ)-cut p r ((s+1:ℕ):ℚ))-2*(carries p (s+1):ℤ)
    rw [hcut]
    constructor <;> omega

/-- Exact p-adic orders of every positive and negative normalized factorial entry. -/
theorem centered_orders (j : Kind) {r s : ℕ} (h5 : 5 < p)
    (hs : 0 < s) (hle : s ≤ half p r) :
    let m := half p r
    padicValRat p (entry j m (m+s) / entry j m m) =
      (r:ℤ) - s.factorization p + 2*(carries p s : ℤ) ∧
    padicValRat p (entry j m (m-s) / entry j m m) =
      3*((r:ℤ) - s.factorization p) - 2*(carries p s : ℤ) := by
  dsimp only
  let m := half p r
  have hlen : p^r = 2*m+1 := by
    have hpodd := Nat.odd_iff.mp ((hp.out.odd_of_ne_two (by omega)).pow (n:=r))
    dsimp [m,half]
    omega
  obtain ⟨hA,hB⟩ := centered_all j h5 hlen s hle
  have hs' : (s:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  rw [cut, if_neg hs', vnat] at hA hB
  change s ≤ m at hle
  change padicValRat p (entry j m (m+s) / entry j m m) = _ ∧ padicValRat p (entry j m (m-s) / entry j m m) = _
  rw [padicValRat.div (entry_ne _ _ _ (by omega)) (entry_ne _ _ _ (by omega)),
    padicValRat.div (entry_ne _ _ _ (by omega)) (entry_ne _ _ _ (by omega))]
  exact ⟨hA,hB⟩

/-- All noncentral terms have positive order. On the negative half the order is at least three. -/
theorem entry_off_order (j : Kind) {r m k : ℕ} (h5 : 5 < p)
    (hn : 2*m+1 = p^r) (hk : k ≤ 2*m) (hne : k ≠ m) :
    1 ≤ padicValRat p (entry j m k / entry j m m) := by
  have hm : half p r = m := by rw [half, ← hn]; omega
  rcases lt_or_gt_of_ne hne with h | h
  · let s := m-k
    have hs : 0 < s := by dsimp [s]; omega
    have hs' : s ≤ m := Nat.sub_le _ _
    have hk' : m-s=k := by dsimp [s]; omega
    have hh := (centered_orders (p:=p) j h5 hs (r:=r) (hm ▸ hs')).2
    rw [hm, hk'] at hh
    have hc := carry_bounds hp.out hs (r:=r) (by omega)
    omega
  · let s := k-m
    have hs : 0 < s := by dsimp [s]; omega
    have hs' : s ≤ m := by dsimp [s]; omega
    have hk' : m+s=k := by dsimp [s]; omega
    have hh := (centered_orders (p:=p) j h5 hs (r:=r) (hm ▸ hs')).1
    rw [hm, hk'] at hh
    have hc := carry_bounds hp.out hs (r:=r) (by omega)
    omega

end Orders
end Four.Tower
