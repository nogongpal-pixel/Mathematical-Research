import Mathlib.Data.Nat.Basic

/-!
The digits are 1536 bits wide. Truncation after each multiplication keeps
the low 1118 digits. This lemma intentionally uses kernel reduction.
-/
namespace MST87.Packed

def width : ℕ := 1536
def length : ℕ := 1118
def cap : ℕ := 1 <<< (width*length)
def cut (n : ℕ) := n &&& (cap-1)
def pack (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => cut (pack d i + ((3*pack d i) <<< (d*(i+1)*width)))
def p1 : ℕ := pack 1 1117
def p3 : ℕ := pack 3 372
def pp (x y : ℕ) : ℕ := cut (x*y)
def pr : ℕ :=
  let a := pp p1 p1
  let b := pp a a
  let c := pp b b
  pp (pp (pp c b) a) (pp p3 (pp p3 p3))
def digit (x i : ℕ) : ℕ := (x >>> (i*width)) % 4
def check (x : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => (digit x (49*i+18) == 0) && (digit x (49*i+32) == 0) &&
      (digit x (49*i+39) == 0) && check x i

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem check_ok : check pr 23 = true := by decide +kernel

end MST87.Packed
