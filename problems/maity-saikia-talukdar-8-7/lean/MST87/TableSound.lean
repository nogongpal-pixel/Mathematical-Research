import MST87.TableProof
import MST87.Sections
namespace MST87
noncomputable section
namespace Seven.Params
open Septic Septic.Certificate
variable {R : Type} [CommRing R] {f : PS →+* R} (p : Params f)

private theorem quick_sound (z : Eqn) (h : (4:R)=0)
    (pass : z.quick 100 128 4096 = true) : p.ev z = 0 :=
  z.sound 100 128 4096 (by decide) (by rw [←Eqn.quick_eq];exact pass) p.k p.x h

theorem resultF (h : (4:R)=0) :
    p.ev (T.bbb 3) * p.ev T.H = p.ev quartic * p.ev T.denB := by
  have z := p.quick_sound _ h T.ftest
  change p.ev (T.bbb 3) * p.ev T.H + ((3:ℕ):R) * p.ev quartic * p.ev T.denB = 0 at z
  push_cast at z
  rw [three h] at z
  linear_combination z

theorem resultP (h : (4:R)=0) :
    p.ev (T.mix 0) * p.ev pD = p.ev pN * p.ev T.denP := by
  have z := p.quick_sound _ h T.ptest
  change p.ev (T.mix 0) * p.ev pD + ((3:ℕ):R) * p.ev pN * p.ev T.denP = 0 at z
  push_cast at z
  rw [three h] at z
  linear_combination z

theorem resultA (h : (4:R)=0) :
    2 * (p.ev (T.a14 0) * p.ev aD^2 + (p.ev aN^2+p.ev aD^2)*p.ev T.den14) = 0 := by
  have z := p.quick_sound _ h T.atest
  change ((2:ℕ):R) * (p.ev (T.a14 0) * p.ev aD^2 +
    (p.ev aN^2+p.ev aD^2)*p.ev T.den14) = 0 at z
  push_cast at z
  exact z

theorem resultB (h : (4:R)=0) (hf : p.ev quartic=0) :
    2 * (p.ev (T.b14 0) * p.ev bD^2 + (p.ev bN^2+p.ev bD^2)*p.ev T.den14B) = 0 := by
  have z := T.exprB.sound 128 144 11000 (by decide) T.passedB p.k p.x h
  change ((2:ℕ):R) * (p.ev (T.b14 0) * p.ev bD^2 +
    (p.ev bN^2+p.ev bD^2)*p.ev T.den14B) +
    ((2:ℕ):R) * p.ev (rows 114 T.listB) * p.ev quartic = 0 at z
  push_cast at z
  rw [hf,mul_zero,add_zero] at z
  exact z

theorem resultR (h : (4:R)=0) (hf : p.ev quartic=0) :
    2 * (p.ev (T.ab3 3)*p.ev T.den12*p.ev rD+p.ev (T.a12 3)*p.ev T.denAB*p.ev rN) = 0 := by
  have z := T.exprR.sound 120 112 4096 (by decide) T.passedR p.k p.x h
  change ((2:ℕ):R) * (p.ev (T.ab3 3)*p.ev T.den12*p.ev rD+
    p.ev (T.a12 3)*p.ev T.denAB*p.ev rN) +
    ((2:ℕ):R) * p.ev (rows 65 T.listR) * p.ev quartic = 0 at z
  push_cast at z
  rw [hf,mul_zero,add_zero] at z
  exact z

end Seven.Params

end
end MST87
