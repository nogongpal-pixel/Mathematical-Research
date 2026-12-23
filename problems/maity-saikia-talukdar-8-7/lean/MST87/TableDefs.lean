import MST87.Septic.Result

namespace MST87
noncomputable section
namespace Septic.T
open Eqn Certificate
local instance : Add Eqn := ⟨Eqn.add⟩
local instance : Mul Eqn := ⟨Eqn.mul⟩
local instance : HPow Eqn ℕ Eqn := ⟨Eqn.pow⟩
def V : Eqn := .add (.c 1) .k
def U : Eqn := .mul (.c 3) (.pow .k 3)
def K : Eqn := .pow .k 2
def G : Eqn := .add .k .x
def H : Eqn := Eqn.x * G * Eqn.k^3
def A (i : ℕ) : Eqn :=
  if i = 0 then K else if i = 1 then K else if i = 2 then .k
  else if i = 4 then Eqn.c 3 * V else .c 0
def B (i : ℕ) : Eqn :=
  if i = 0 then H else if i = 3 then G * Eqn.k^3
  else if i = 5 then G^2 * V * Eqn.x else if i = 6 then Eqn.x^2 * V else .c 0

def term (a b : ℕ → Eqn) (i j : ℕ) : Eqn :=
  if j ≤ i then V * a j * b (i-j) else U * a j * b (i+7-j)
def conv (a b : ℕ → Eqn) (i : ℕ) : Eqn :=
  let t := term a b i
  t 0 + t 1 + t 2 + t 3 + t 4 + t 5 + t 6
def aa := conv A A
def aaa := conv aa A
def bbb := conv (conv B B) B
def a4 := conv aa aa
def a7 := conv a4 aaa
def a14 := conv a7 a7
def mix := conv a14 bbb
def denA := V^2 * K^3
def denB := V^2 * H^3
def den14 := V^13 * K^14
def denP := V * den14 * denB
def testP := mix 0 * pD + Eqn.c 3 * pN * denP
def testA := Eqn.c 2 * (a14 0 * aD^2 + (aN^2 + aD^2) * den14)
def testF := bbb 3 * H + Eqn.c 3 * quartic * denB

set_option maxRecDepth 64000
set_option maxHeartbeats 4000000
def b7 := conv (conv (conv B B) (conv B B)) bbb
def b14 := conv b7 b7
def a12 := conv (conv aaa aaa) (conv aaa aaa)
def ab3 := conv aaa bbb
def den14B := V^13 * H^14
def den12 := V^11 * K^12
def denAB := V * denA * denB
def testB := Eqn.c 2 * (b14 0 * bD^2 + (bN^2 + bD^2) * den14B)
def testR := Eqn.c 2 * (ab3 3 * den12 * rD + a12 3 * denAB * rN)


end Septic.T

end
end MST87
