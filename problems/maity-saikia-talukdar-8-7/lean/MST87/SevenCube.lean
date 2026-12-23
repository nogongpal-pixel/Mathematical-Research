import MST87.Section

namespace MST87
open PowerSeries Finset
noncomputable section
namespace Seven

def c0 (C a d b : PS) : PS := C*C*C + 6*(a*d*b)
def c1 (C a d b : PS) : PS := 3*(C*C*a) + 3*(C*b*b) + 3*(d*d*b)
def c2 (C a d b : PS) : PS := 3*(C*C*d) + 3*(C*a*a) + 3*(a*b*b)
def c3 (C a d b : PS) : PS := 6*(C*a*d) + a*a*a + 3*(d*b*b)
def c4 (C a d b : PS) : PS := 3*(C*C*b) + 3*(C*d*d) + 3*(a*a*d)
def c5 (C a d b : PS) : PS := 6*(C*a*b) + 3*(a*d*d) + b*b*b
def c6 (C a d b : PS) : PS := 6*(C*d*b) + 3*(a*a*b) + d*d*d

lemma cube_sections (C a d b : PS) (hC : Mono 0 C) (ha : Mono 1 a) (hd : Mono 2 d) (hb : Mono 4 b) :
    proj 0 ((C+a+d+b)^3) = c0 C a d b ∧
    proj 1 ((C+a+d+b)^3) = c1 C a d b ∧
    proj 3 ((C+a+d+b)^3) = c3 C a d b ∧
    proj 5 ((C+a+d+b)^3) = c5 C a d b ∧
    proj 6 ((C+a+d+b)^3) = c6 C a d b := by
  have m0 : Mono 0 (c0 C a d b) :=
    (((hC.mul hC).mul hC).add (((ha.mul hd).mul hb).cmul 6))
  have m1 : Mono 1 (c1 C a d b) :=
    (((((hC.mul hC).mul ha).cmul 3).add (((hC.mul hb).mul hb).cmul 3)).add (((hd.mul hd).mul hb).cmul 3))
  have m2 : Mono 2 (c2 C a d b) :=
    (((((hC.mul hC).mul hd).cmul 3).add (((hC.mul ha).mul ha).cmul 3)).add (((ha.mul hb).mul hb).cmul 3))
  have m3 : Mono 3 (c3 C a d b) :=
    (((((hC.mul ha).mul hd).cmul 6).add ((ha.mul ha).mul ha)).add (((hd.mul hb).mul hb).cmul 3))
  have m4 : Mono 4 (c4 C a d b) :=
    (((((hC.mul hC).mul hb).cmul 3).add (((hC.mul hd).mul hd).cmul 3)).add (((ha.mul ha).mul hd).cmul 3))
  have m5 : Mono 5 (c5 C a d b) :=
    (((((hC.mul ha).mul hb).cmul 6).add (((ha.mul hd).mul hd).cmul 3)).add ((hb.mul hb).mul hb))
  have m6 : Mono 6 (c6 C a d b) :=
    (((((hC.mul hd).mul hb).cmul 6).add (((ha.mul ha).mul hb).cmul 3)).add ((hd.mul hd).mul hd))
  have e : (C+a+d+b)^3 = c0 C a d b + c1 C a d b + c2 C a d b + c3 C a d b + c4 C a d b + c5 C a d b + c6 C a d b := by
    unfold c0 c1 c2 c3 c4 c5 c6
    ring
  rw [e]
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp only [proj_add,m0.this,m1.other (by decide : 1 ≠ 0),m2.other (by decide : 2 ≠ 0),m3.other (by decide : 3 ≠ 0),m4.other (by decide : 4 ≠ 0),m5.other (by decide : 5 ≠ 0),m6.other (by decide : 6 ≠ 0), add_zero]
  · simp only [proj_add,m0.other (by decide : 0 ≠ 1),m1.this,m2.other (by decide : 2 ≠ 1),m3.other (by decide : 3 ≠ 1),m4.other (by decide : 4 ≠ 1),m5.other (by decide : 5 ≠ 1),m6.other (by decide : 6 ≠ 1), zero_add, add_zero]
  · simp only [proj_add,m0.other (by decide : 0 ≠ 3),m1.other (by decide : 1 ≠ 3),m2.other (by decide : 2 ≠ 3),m3.this,m4.other (by decide : 4 ≠ 3),m5.other (by decide : 5 ≠ 3),m6.other (by decide : 6 ≠ 3), zero_add, add_zero]
  · simp only [proj_add,m0.other (by decide : 0 ≠ 5),m1.other (by decide : 1 ≠ 5),m2.other (by decide : 2 ≠ 5),m3.other (by decide : 3 ≠ 5),m4.other (by decide : 4 ≠ 5),m5.this,m6.other (by decide : 6 ≠ 5), zero_add, add_zero]
  · simp only [proj_add,m0.other (by decide : 0 ≠ 6),m1.other (by decide : 1 ≠ 6),m2.other (by decide : 2 ≠ 6),m3.other (by decide : 3 ≠ 6),m4.other (by decide : 4 ≠ 6),m5.other (by decide : 5 ≠ 6),m6.this, zero_add, add_zero]

end Seven

end
end MST87
