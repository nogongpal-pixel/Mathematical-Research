/-
Model ID: GPT-6 (exact ID unavailable)
Simple coordinate i in decimal digit i, least significant first.
For E use the chain on 0,...,n-2 with branch n-1 at 2, for F the chain
0,...,3 with double edge at 1,2. The list is untrusted input.
-/
namespace BKN.Planes
set_option maxRecDepth 4000
set_option maxHeartbeats 12000000

def digit (r i : Nat) : Nat := r / (10^i) % 10

/-- Negative off-diagonal contribution to row i of the Cartan matrix. -/
def adjacent (n r i : Nat) : Nat :=
  if n == 2 then (if i == 0 then 3 * digit r 1 else digit r 0)
  else if n == 4 then
    match i with
    | 0 => digit r 1
    | 1 => digit r 0 + 2 * digit r 2
    | 2 => digit r 1 + digit r 3
    | _ => digit r 2
  else if i == n-1 then digit r 2
  else (if i == 0 then 0 else digit r (i-1)) +
    (if i == n-2 then 0 else digit r (i+1)) +
    (if i == 2 then digit r (n-1) else 0)

def has (r : Nat) : List Nat → Bool
  | [] => false
  | x::xs => (x == r) || has r xs

def ordered (bound : Nat) : List Nat → Bool
  | [] => true
  | x::xs => (decide (bound < x)) && ordered x xs

def simple (r : Nat) (n : Nat) := (List.range n).any (fun i => r == 10^i)

def closed (n : Nat) (rs : List Nat) (r i : Nat) : Bool :=
  let a := digit r i
  let b := adjacent n r i
  if b < a then r == 10^i
  else decide (b-a < 10) && has (r - a * 10^i + (b-a)*10^i) rs

def certificate (n : Nat) (rs : List Nat) : Bool :=
  ordered 0 rs && (List.range n).all (fun i => has (10^i) rs) &&
  rs.all (fun r => decide (r < 10^n) &&
    (List.range n).all (closed n rs r) &&
    (simple r n || (List.range n).any (fun i => decide (adjacent n r i < 2*digit r i))))

/-- The second argument in the Euclidean algorithm starts at most
nine and decreases at every nonterminal step. -/
def euclid : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | k+1, a, b => if b == 0 then a else euclid k b (a % b)

def insertDirection (i j r : Nat) (seen : List Nat) : List Nat :=
  let a := digit r i
  let b := digit r j
  let d := euclid 10 a b
  let v := (a / d)*10 + b / d
  if (d == 0) || has v seen then seen else v::seen

def lines (rs : List Nat) (i j : Nat) : Nat :=
  (rs.foldl (fun seen r => insertDirection i j r seen) []).length

/-- Base 100, digit k records the number of pairs giving k lines.
There are at most 28 pairs, hence no carry. -/
def histogram (n : Nat) (rs : List Nat) : Nat :=
  (List.range n).foldl (fun a j =>
    (List.range j).foldl (fun b i => b + 100^(lines rs i j)) a) 0

def check (n : Nat) (rs : List Nat) (size c3 c4 c5 c6 c8 : Nat) : Bool :=
  (rs.length == size) && certificate n rs &&
    (histogram n rs == c3*100^3 + c4*100^4 + c5*100^5 + c6*100^6 + c8*100^8)

def G2 : List Nat :=
  [1, 10, 11, 12, 13, 23]

theorem checkG2 : check 2 G2 6 0 0 0 1 0 = true := rfl

def F4 : List Nat :=
  [1, 10, 11, 100, 110, 111, 120, 121,
   122, 1000, 1100, 1110, 1111, 1120, 1121, 1122,
   1220, 1221, 1222, 1231, 1232, 1242, 1342, 2342]

theorem checkF4 : check 4 F4 24 0 1 0 5 0 = true := rfl

def E8 : List Nat :=
  [1, 10, 11, 100, 110, 111, 1000, 1100,
   1110, 1111, 10000, 11000, 11100, 11110, 11111, 100000,
   110000, 111000, 111100, 111110, 111111, 1000000, 1100000, 1110000,
   1111000, 1111100, 1111110, 1111111, 10000000, 10000100, 10000110, 10000111,
   10001100, 10001110, 10001111, 10001210, 10001211, 10001221, 10011100, 10011110,
   10011111, 10011210, 10011211, 10011221, 10012210, 10012211, 10012221, 10012321,
   10111100, 10111110, 10111111, 10111210, 10111211, 10111221, 10112210, 10112211,
   10112221, 10112321, 10122210, 10122211, 10122221, 10122321, 10123321, 11111100,
   11111110, 11111111, 11111210, 11111211, 11111221, 11112210, 11112211, 11112221,
   11112321, 11122210, 11122211, 11122221, 11122321, 11123321, 11222210, 11222211,
   11222221, 11222321, 11223321, 11233321, 20012321, 20112321, 20122321, 20123321,
   20123421, 20123431, 20123432, 21112321, 21122321, 21123321, 21123421, 21123431,
   21123432, 21222321, 21223321, 21223421, 21223431, 21223432, 21233321, 21233421,
   21233431, 21233432, 21234421, 21234431, 21234432, 21234531, 21234532, 21234542,
   31234531, 31234532, 31234542, 31234642, 31235642, 31245642, 31345642, 32345642]

theorem checkE8 : check 8 E8 120 0 1 0 11 16 = true := rfl

def E7 : List Nat :=
  [1, 10, 11, 100, 110, 111, 1000, 1100,
   1110, 1111, 10000, 11000, 11100, 11110, 11111, 100000,
   110000, 111000, 111100, 111110, 111111, 1000000, 1000100, 1000110,
   1000111, 1001100, 1001110, 1001111, 1001210, 1001211, 1001221, 1011100,
   1011110, 1011111, 1011210, 1011211, 1011221, 1012210, 1012211, 1012221,
   1012321, 1111100, 1111110, 1111111, 1111210, 1111211, 1111221, 1112210,
   1112211, 1112221, 1112321, 1122210, 1122211, 1122221, 1122321, 1123321,
   2012321, 2112321, 2122321, 2123321, 2123421, 2123431, 2123432]

theorem checkE7 : check 7 E7 63 0 5 5 11 0 = true := rfl

def E6 : List Nat :=
  [1, 10, 11, 100, 110, 111, 1000, 1100,
   1110, 1111, 10000, 11000, 11100, 11110, 11111, 100000,
   100100, 100110, 100111, 101100, 101110, 101111, 101210, 101211,
   101221, 111100, 111110, 111111, 111210, 111211, 111221, 112210,
   112211, 112221, 112321, 212321]

theorem checkE6 : check 6 E6 36 1 8 5 1 0 = true := rfl

end BKN.Planes

#print axioms BKN.Planes.checkE6
#print axioms BKN.Planes.checkE7
#print axioms BKN.Planes.checkE8
#print axioms BKN.Planes.checkF4
#print axioms BKN.Planes.checkG2
