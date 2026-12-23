import MST87.TableDefs
import MST87.Convolution
import MST87.Params

namespace MST87
noncomputable section
namespace Seven
open Septic
variable {R : Type} [CommRing R] {f : PS →+* R}
namespace Params
variable (p : Params f)
def ev (u : Eqn) : R := u.run p.k p.x
lemma add_ev (u v : Eqn) : p.ev (.add u v) = p.ev u + p.ev v := rfl
lemma mul_ev (u v : Eqn) : p.ev (.mul u v) = p.ev u * p.ev v := rfl
lemma pow_ev (u : Eqn) (n : ℕ) : p.ev (.pow u n) = p.ev u ^ n := rfl
lemma scalar_properties :
    IsUnit p.k ∧ IsUnit p.x ∧ IsUnit (1+p.k) ∧ IsUnit (p.k+p.x) ∧
    (1+p.k)*p.a^7= -p.k^3 ∧ p.k^2*p.b= -(1+p.k)*p.a^4 ∧
    (p.k+p.x)*p.a*p.e= -p.x ∧ p.a^2*p.f= -(p.k+p.x) :=
  scalar _ _ _ _ _ _ _ _ p.ha p.hd p.hc p.hk p.hx p.hprod p.hprod' p.hclass p.hmix

lemma ve : p.ev T.V = 1 + p.k := by simp [ev,T.V,Eqn.run]
lemma ue (h : (4:R)=0) : p.ev T.U = p.ev T.V * p.a^7 := by
  rw [ve,p.scalar_properties.2.2.2.2.1]
  change ((3:ℕ):R) * p.k^3 = _
  push_cast
  linear_combination p.k^3*h

def Repr (z : PS) (c d : R) (v : ℕ → Eqn) : Prop :=
  ∀ i, i<7 → d * f (proj i z) = c * p.a^i * p.ev (v i)

variable {p} {z w : PS} {c d g l : R} {v u : ℕ → Eqn}

theorem Repr.slot (hz : p.Repr z c d v) (hw : p.Repr w g l u) (h : (4:R)=0)
    (i j : ℕ) (hi : i<7) (hj : j<7) :
    p.ev T.V * d * l * f (slotMul z w i j) =
      c*g * p.a^i * p.ev (T.term v u i j) := by
  have hu := hw (Seven.slot i j) (by unfold Seven.slot; split <;> omega)
  rw [slotMul,map_mul,show ∀ a b : R, p.ev T.V * d * l * (a*b) =
    p.ev T.V * ((d*a)*(l*b)) by intros; ring,hz j hj,hu]
  unfold T.term Seven.slot
  split_ifs with hji
  · change _ = _ * (p.ev T.V * p.ev (v j) * p.ev (u (i-j)))
    have he : p.a^j * p.a^(i-j) = p.a^i := by rw [← pow_add,Nat.add_sub_of_le hji]
    linear_combination c*g*p.ev T.V*p.ev (v j)*p.ev (u (i-j))*he
  · change _ = _ * (p.ev T.U * p.ev (v j) * p.ev (u (i+7-j)))
    rw [p.ue h]
    have he : p.a^j * p.a^(i+7-j) = p.a^i * p.a^7 := by
      rw [←pow_add,←pow_add,Nat.add_sub_of_le (by omega)]
    linear_combination c*g*p.ev T.V*p.ev (v j)*p.ev (u (i+7-j))*he

theorem Repr.mul (hz : p.Repr z c d v) (hw : p.Repr w g l u) (h : (4:R)=0) :
    p.Repr (z*w) (c*g) (p.ev T.V * d * l) (T.conv v u) := by
  intro i hi
  rw [proj_mul i hi]
  simp only [map_add, mul_add,hz.slot hw h i 0 hi (by decide),
    hz.slot hw h i 1 hi (by decide),
    hz.slot hw h i 2 hi (by decide),
    hz.slot hw h i 3 hi (by decide),
    hz.slot hw h i 4 hi (by decide),
    hz.slot hw h i 5 hi (by decide),
    hz.slot hw h i 6 hi (by decide)]
  simp only [←mul_add]
  rfl

end Params
end Seven

end
end MST87
