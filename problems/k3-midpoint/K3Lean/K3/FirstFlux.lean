import K3.MonotoneStrip
import K3.Between

/-! Area of a mixed rectangle from each projection. -/
open Set MeasureTheory
noncomputable section
namespace K3.Partial
open Between

variable {x y u v : ℝ}

def domain (x y u v : ℝ) := strip (fun p => S p u) (fun p => S p v) x y
def transfer (p : ℝ × ℝ) := (Chart.v p.1 p.2,Chart.a p.1 p.2)

theorem param (hx : x ∈ I) (hy : y ∈ I) (hu : u ∈ band width) (hv : v ∈ band width)
    (huv : u ≤ v) {p : ℝ × ℝ} (hp : p ∈ domain x y u v) :
    ∃ w ∈ Icc u v, S p.1 w = p.2 := by
  change p.2 ∈ S p.1 '' Icc u v
  rw [interval_S (I_sub hx hy hp.1) hu hv huv]
  exact hp.2

theorem valid_domain (hx : x ∈ I) (hy : y ∈ I) (hu : u ∈ band width) (hv : v ∈ band width)
    (huv : u ≤ v) (p : ℝ × ℝ) (hp : p ∈ domain x y u v) : Chart.good p.1 p.2 := by
  obtain ⟨w,_,h⟩ := param hx hy hu hv huv hp
  rw [← h]
  exact valid (I_sub hx hy hp.1) w

theorem image_domain (hx : x ∈ I) (hy : y ∈ I) (hxy : x ≤ y)
    (hu : u ∈ band width) (hv : v ∈ band width) (huv : u ≤ v) :
    transfer '' domain x y u v = strip (normal x) (normal y) u v := by
  ext ⟨w,b⟩
  constructor
  · rintro ⟨⟨t,s⟩,hp,h⟩
    have ht : t ∈ Icc x y := hp.1
    obtain ⟨r,hr,he⟩ := param hx hy hu hv huv hp
    change S t r = s at he
    subst s
    change (Chart.v t (S t r),normal t r) = (w,b) at h
    rw [solve (I_sub hx hy ht) (band_sub hu hv hr)] at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    have hN := normal_mono (band_sub hu hv hr)
    exact ⟨hr,hN hx (I_sub hx hy ht) ht.1,hN (I_sub hx hy ht) hy ht.2⟩
  intro hb
  have hw : w ∈ Icc u v := hb.1
  have hw' := band_sub hu hv hw
  have he : b ∈ Icc (normal x w) (normal y w) := hb.2
  rw [← interval_normal hx hy hw' hxy] at he
  obtain ⟨t,ht,rfl⟩ := he
  have ht' := I_sub hx hy ht
  refine ⟨(t,S t w),⟨ht,inv_mono ht' hu hw' hw.1,inv_mono ht' hw' hv hw.2⟩,?_⟩
  exact Prod.ext (solve ht' hw') rfl

theorem balance (hx : x ∈ I) (hy : y ∈ I) (hxy : x ≤ y)
    (hu : u ∈ band width) (hv : v ∈ band width) (huv : u ≤ v)
    (hm : volume.real (transfer '' domain x y u v) = volume.real (domain x y u v)) :
    (∫ q in u..v, normal y q - normal x q) = ∫ p in x..y, S p v - S p u := by
  rw [image_domain hx hy hxy hu hv huv, domain] at hm
  have hU : ContinuousOn (fun p => S p u) (Icc x y) :=
    (fixed_slope S_cont hu).mono (I_sub hx hy)
  have hV : ContinuousOn (fun p => S p v) (Icc x y) :=
    (fixed_slope S_cont hv).mono (I_sub hx hy)
  have hX := (fixed_row normal_cont hx).mono (band_sub hu hv)
  have hY := (fixed_row normal_cont hy).mono (band_sub hu hv)
  rw [area hX hY huv (fun q hq => normal_mono (band_sub hu hv hq) hx hy hxy),
    area hU hV hxy (fun p hp => inv_mono (I_sub hx hy hp) hu hv huv)] at hm
  exact hm

end K3.Partial
