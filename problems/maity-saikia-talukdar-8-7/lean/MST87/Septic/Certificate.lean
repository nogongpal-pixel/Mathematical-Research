import MST87.Septic.Fast

/-!
Finite algebra at the end of the septic dissection. The parameters
pN/pD, rN/rD, aN/aD, bN/bD encode the rational expressions
P, r, S(k), S(t) in the accompanying seven.md. Only pN and pD
require coefficients modulo 4. The other three pairs occur with
a factor of 2 and so are stored modulo 2. Rows are in increasing
degree of x. The i-th two-bit digit, counted from the right, is
the coefficient of k^i.

The proof checks the tables themselves. Their identification with
the theta sections is external to this module. The quartic quotient
can be supplied by any source since its product is checked fully.
-/
noncomputable section
namespace MST87.Septic
open Eqn
namespace Certificate
local instance : Add Eqn := ⟨Eqn.add⟩
local instance : Mul Eqn := ⟨Eqn.mul⟩
local instance : HPow Eqn ℕ Eqn := ⟨Eqn.pow⟩
def row (n : ℕ) : ℕ → Eqn := Nat.rec (motive := fun _ => ℕ → Eqn)
   (fun _ => .c 0) (fun _ f v => .add (.c (v%4)) (.mul .k (f (v/4)))) n
def rows (n : ℕ) : List ℕ → Eqn := List.rec (motive := fun _ => Eqn)
   (.c 0) (fun v _ f => .add (row n v) (.mul .x f))

def pN : Eqn := rows 21 [
  0x1232180000,
  0x2cca48d0000,
  0x8bd9704000,
  0xf3b9916c00,
  0x2a157d5b00,
  0x61ca6a280,
  0xcafa53c4,
  0x6c63c308,
  0x25349636,
  0xff7ddd0]

def pD : Eqn := rows 15 [
  0x0,
  0x0,
  0x0,
  0x16940000,
  0xfaf0000,
  0x3ebc000,
  0x5a5000]

def rN : Eqn := rows 12 [
  0x514000,
  0x0,
  0x45100,
  0x11440,
  0x1450,
  0x1515]

def rD : Eqn := rows 12 [
  0x0,
  0x0,
  0x404040,
  0x101010,
  0x40404,
  0x10101]

def aN : Eqn := rows 7 [
  0x1445]

def aD : Eqn := rows 5 [
  0x110]

def bN : Eqn := rows 25 [
  0x1000000000000,
  0x0,
  0x100000000000,
  0x50000000000,
  0x4000000000,
  0x0,
  0x1000000000,
  0x500000000,
  0x140000000,
  0x55000000,
  0x15400000,
  0x5500000,
  0x1540000,
  0x0,
  0x0,
  0x50500,
  0x14140,
  0x0,
  0x1111]

def bD : Eqn := rows 19 [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x1100000000,
  0x0,
  0x0,
  0x0,
  0x11000000,
  0x0,
  0x1010000,
  0x0,
  0x101000]

def quartic : Eqn := rows 5 [
  0x300,
  0x100,
  0xf0,
  0x3b,
  0x5]

/-- An explicit witness for the multiple of the quartic. -/
def qtable : List ℕ := [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x82828282828200000000000082828282828200000000000000000000000000000000000,
  0xa22222222222800000000000a2222222222280000000000000000000000000000000000,
  0x220aa00aa00a820000000000220aa00aa00a82000000000000000000000000000000000,
  0xa00aa00aa00a000000000000a00aa00aa00a0000000000000000000000000000000000,
  0x228080808080a20000000000228080808080a200000000000000000000000000000000,
  0x8aaaaaaaaaaa2000000000008aaaaaaaaaaa20000000000000000000000000000000,
  0x2aa00aa00aa02000000000002aa00aa00aa02000000000000000000000000000000,
  0x802020202020a00000000000802020202020a000000000000000000000000000000,
  0x2a0aaa0aaa0a8000000000002a0aaa0aaa0a800000000000000000000000000000,
  0x2d65c20f4a87ef60088208822f6d4a87c20f6d620000000000000000000000000000,
  0x3b962ffa8d78b44c2aa00aa0131e2ffa8d7896642000000000000000000000000000,
  0x10e038ca986a282aa080208010e038ca986a08aa8000000000000000000000000000,
  0x539ea5be859efe882082a08251340f142f34f60a800000000000000000000000000,
  0x3deb76a0f6026b4b0288208837e1fe287e8ac941220000000000000000000000000,
  0x1fc69901718b6ec762208020b56e3b2353a9666d62000000000000000000000000,
  0x1c5cf4223c0228d6e088a088947cfcaab48a88f6c0000000000000000000000000,
  0xd4e3b7953f17c374202a2a2a564bb7953f176bf60a00000000000000000000000,
  0x57d18f2ae7aa1279caaa20aaddd9a5804d0012716a0000000000000000000000,
  0x52956b4d2b4d5b5a6020a8205a9f41e781e751da480000000000000000000000,
  0x145c20ed2647b2b1248a088a347e28ed26479a19240000000000000000000000,
  0xacaf13106f9ae997762a208a842f11bac5304b37fea00000000000000000000,
  0x2e3077bb011b2781dc0020000610fd9923390d8354000000000000000000000,
  0xa875b0b6829ca241900a220a8ad5b294a0be80c99200000000000000000000,
  0x1af0df809242aa9ae76802a238f27722b060a8186f4a000000000000000000,
  0x4621ce3a5c32b0b9b0a0a8206603ee3a5c3238bb388000000000000000000,
  0x2f40da53fa5bff190202a0a28562da53fa5bf599a2a00000000000000000,
  0xed8440d2f2d817de1aa00a0a6d86ca785872377c30aa0000000000000000,
  0x38fa01c700af9257a9caaaa0b2faa9edaa05185d01ea0000000000000000,
  0x94e7c01f04b598d2e40aa2801eede2b5ae1f1af2ce8a000000000000000,
  0x91b4ac4b0c4917d70a20800a339624c384c1bd778a2a00000000000000,
  0x1d64b12953814e6f68028020b7cc130b71a346c5682200000000000000,
  0x3cfc5e221c8228f66a08a088b4dc56aa940a88d64a8000000000000000,
  0x5c639d9fb5b5615620828a2adecb9d9fb5b5c9d40aa8a000000000000,
  0x5779af08652a9051680820aadd7185a2cf809059c8a2000000000000,
  0xdabfeb6501edd9d0eaa88820d2b5c1cfab47d350c288200000000000,
  0x345c88e706ed981b862a228a147e80e706edb0b386a02a0000000000,
  0x860f13b86fb8c31576a0208aae8f1112c51261b5fe2a00000000000,
  0x2c1a5f938339af897e0a2800043ad5b1a11b858bf60a08000000000,
  0x82ff909c829e80c9b8222a0aa05f92bea0bca241ba280800000000,
  0x325075a89240a838674228a21052dd0ab062aabaef602a00000000,
  0xeea1641276b292b990080820ce83441276b21abb1828a00000000,
  0xa887ba7cbad4305122a8282000ad32f4325cb8d38a8880000000,
  0x561a4f205f2a0130188228aafe90c58af58003ba382828000000,
  0xb2b98db0cf9a5fa1408a208ab211a71a6530d529e000000000,
  0x4d51c50b090b6c72e4020202c5f14d0b090be6d06e000000000,
  0x1450bce46ce47034d8888888b4781ce46ce45894f0000000000,
  0x208a2222222202a800000000208a2222222202a8000000000]

def quotient : Eqn := rows 142 qtable


/-- Cleared numerator. Its reduction vanishes modulo the quartic and 4. -/
def polynomial : Eqn :=
 let sN := rD + rN
 (pN + pD) * aD^6 * bD * rD^6 * rN +
    Eqn.c 2 * pD * (aN^3 * aD^3 * bD * rD^3 * rN^2 * (rD^2+rN*sN) +
    bN * sN * aD^6 * rD^6 + aN^6 * bD * rN^6 * sN + aD^6 * bD * rD^7)

def check := polynomial + quotient * quartic
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def rpack (k n : ℕ) : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ)
   (fun _ => 0) (fun _ f v => (v%4)+k*f (v/4)) n
def rspack (k x n : ℕ) : List ℕ → ℕ := List.rec (motive := fun _ => ℕ)
   0 (fun v _ f => rpack k n v + x*f)

theorem rpack_eval (k x n v : ℕ) :
    simple k x (row n v) = rpack k n v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => exact congrArg (fun a => v%4+k*a) (ih (v/4))

theorem rspack_eval (k x n : ℕ) (vs : List ℕ) :
    simple k x (rows n vs) = rspack k x n vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih => exact congrArg₂ (fun a b => a+x*b) (rpack_eval k x n v) ih

def chk (k x : ℕ) := simple k x polynomial + rspack k x 142 qtable * simple k x quartic

theorem chk_eval (k x : ℕ) : simple k x check = chk k x :=
  congrArg (fun a => simple k x polynomial + a * simple k x quartic)
    (rspack_eval k x 142 qtable)

def fit (w l d : ℕ) : Bool :=
  let b := 2^w
  let m := b^l
  let high := b^d
  let v := chk b m
  let mask := (3*high-3)/(b-1)
  decide (chk 1 1 < b) && decide (chk b 1 < m) &&
    decide (v < high) && ((v &&& mask) == 0)

/-- A radix of 2^64 with 160 digits per row suffices for the 11,000-slot check. -/
theorem checked : fit 64 160 11000 = true := by decide +kernel

end Certificate
end MST87.Septic
end
