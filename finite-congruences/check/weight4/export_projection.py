"""Generate the projected elementary system and its integral witnesses.

Run with Python 3.10+, optionally pointing the first argument at a Four folder
and the optional second argument at w4cert.json. The Lean verifier checks
every witness against every projected row using the kernel.
"""
import json
import sys
from fractions import Fraction
from math import lcm
from pathlib import Path

directory = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parents[2]/"lean"/"Four"
directory.mkdir(exist_ok=True, parents=True)
source = Path(sys.argv[2]) if len(sys.argv) > 2 else Path(__file__).with_name("w4cert.json")
db = json.loads(source.read_text())
assert len(db["rows"]) == 1138 and len(db["columns"]) == 373
cols = 240
rows = [[(i + 1, c) for i, c in r if i < cols] for r in db["rows"][:1132]]
size = 48
chunks = [rows[i:i+size] for i in range(0, len(rows), size)]

header = """import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Tactic.Ring

/-! # Formal weight-four projection of all elementary rows

Generated from w4cert.json. The 1,132 rows retain their order, including
zero rows. As in Four.Linear, columns are one-based. Columns 1 through 192
are triples, 193 through 240 are doubles, and higher columns disappear.
These are formal variables and do not assume any independence of sums
as functions of the prime.
-/

namespace Four.WeightFour.Projection

abbrev Row := List (ℕ × ℤ)

def evalRow {K : Type*} [CommRing K] (v : ℕ → K) : Row → K
  | [] => 0
  | (i,n) :: t => (n : K) * v i + evalRow v t

"""
for n, chunk in enumerate(chunks):
    header += f'def block{n} : List Row := [\n  '
    header += ',\n  '.join('[' + ', '.join(f'({i},{c})' for i,c in r) + ']' for r in chunk)
    header += ']\n\n'
header += 'def elementary : List Row :=\n  '
header += ' ++\n  '.join(f'block{n}' for n in range(len(chunks)))
header += """

variable {K : Type*} [CommRing K]

def Holds (v : ℕ → K) : Prop := ∀ r ∈ elementary, evalRow v r = 0

theorem eval_of_holds {v : ℕ → K} (h : Holds v) (i : ℕ) :
    evalRow v (elementary[i]?.getD []) = 0 := by
  cases he : elementary[i]? with
  | none => rfl
  | some r => exact h r (List.mem_of_getElem? he)

/-- The projected equations of Theorem 6.1, in order. -/
def Extra (v : ℕ → K) : Prop :=
  4*v 232 - 2*v 240 = 0 ∧
  36*v 167 + 4*v 192 + 2*v 240 = 0 ∧
  72*v 165 - 40*v 192 - 32*v 240 = 0

end Four.WeightFour.Projection
"""
(directory/'W4IndependentRows.lean').write_text(header)

# Compute the five integral test vectors by exact back substitution.
pivots = {}
for row in rows:
    r = {i: Fraction(n) for i,n in row}
    while r:
        k = min(r)
        if k not in pivots:
            pivots[k] = {i:v/r[k] for i,v in r.items()}
            break
        v = r[k]
        for i,u in pivots[k].items():
            r[i] = r.get(i,0) - v*u
            if not r[i]:
                r.pop(i)
free = [i for i in range(1,cols+1) if i not in pivots]
assert free == [187,190,192,239,240]
data = {}
for x in free:
    v = {i:Fraction(int(i == x)) for i in range(1,cols+1)}
    for k,r in sorted(pivots.items(), reverse=True):
        v[k] = -sum(v[i]*u for i,u in r.items() if i != k)
    assert all(not sum(v[i]*u for i,u in row) for row in rows)
    d = lcm(*(v[i].denominator for i in v))
    data[x] = [int(v[i]*d) for i in v]
    assert d == (1 if x <= 192 else 16)

# Each signed entry is stored as one byte with excess 128.
text = """import Four.W4IndependentRows

/-! # Five integral witnesses for the projected system

The numbers pack bytes in increasing column order with bias 128. Each
witness is checked on all 1,132 rows. No results of elimination are
assumed by the verifier.
-/
namespace Four.WeightFour.Projection

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

def unpack (n i : ℕ) : ℤ :=
  (((n / 256^(i-1)) % 256 : ℕ) : ℤ) - 128

"""
for x in free:
    vals=data[x]
    assert all(-128 <= v < 128 for v in vals)
    z=sum((n+128)*256**i for i,n in enumerate(vals))
    text+=f'def witness{x} : ℕ → ℤ := unpack\n  0x{z:x}\n\n'
text+="""def testRow (r : Row) : Bool :=
  """ + ' &&\n  '.join(f'(evalRow witness{i} r == 0)' for i in free)+'\n\n'
for n,chunk in enumerate(chunks):
    text+=f'private theorem test{n} : block{n}.all testRow = true := by decide +kernel\n'
text+='\n'
text+='theorem elementary_checked : elementary.all testRow = true := by\n'
text+='  simp only [elementary, List.all_append,\n    '+',\n    '.join(', '.join(f'test{j}' for j in range(i,min(i+8,len(chunks)))) for i in range(0,len(chunks),8))+', Bool.and_true]\n'
text+='\nend Four.WeightFour.Projection\n'
(directory/'W4IndependentData.lean').write_text(text)
