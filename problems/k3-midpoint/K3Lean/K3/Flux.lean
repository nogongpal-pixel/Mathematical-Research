import K3.FirstFlux
import K3.ChartArea
import K3.SecondFlux

/-! A weak form of harmonicity from area conservation.
The identities include rectangles abutting the edge and crossing the fold. -/
namespace K3.Partial
open Set
variable {x y u v : ℝ}

theorem first_closed (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1/8)
    (hu : -width ≤ u) (huv : u ≤ v) (hv : v ≤ width) :
    (∫ q in u..v, normal y q - normal x q) = ∫ p in x..y, S p v - S p u := by
  have hx' : x ∈ I := ⟨hx,hxy.trans hy⟩
  have hy' : y ∈ I := ⟨hx.trans hxy,hy⟩
  have hu' : u ∈ band width := ⟨hu,huv.trans hv⟩
  have hv' : v ∈ band width := ⟨hu.trans huv,hv⟩
  exact balance hx' hy' hxy hu' hv' huv
    (ChartArea.map_mass_all (valid_domain hx' hy' hu' hv' huv))

end K3.Partial
