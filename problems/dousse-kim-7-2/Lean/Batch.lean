import QProof.CenterBase

namespace DK72.Packed
set_option maxRecDepth 200000
set_option maxHeartbeats 0
def base : Nat := 2^248
def calcRow (w m : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat)
    (fun _ => 1)
    (fun _ prev n => Nat.rec (motive := fun _ => Nat)
      1 (fun i v => v + ((prev (i+1) + prev i) <<< (w * (i+1)))) n) m
def row := calcRow 248
def mass := calcRow 0
def every (p : Nat → Bool) (a : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i b => p i && b) a

def strip (m n : Nat) : Nat :=
  (row m n >>> (248 * (m*n / 2))) % (1 <<< (248 * (m+3)))
def adjacent (x : Nat) : Bool :=
  decide ((x % base) + ((x >>> 496) % base) ≤ 2 * ((x >>> 248) % base))
def many (m n : Nat) : Bool :=
  every (fun i => decide (m*n+m ≤ 2*(m*n/2+i+1)) ||
    adjacent (strip m n >>> (248*i))) (m/2)
def square (a : Nat) : Bool :=
  every (fun m => every (fun n => decide (n < m) || many m n) a) a
