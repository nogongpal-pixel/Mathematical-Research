"""Emit the six weight-four operator rows and verify their integral tests.

The right-hand sides in the Lean file are recomputed and checked by Lean.
Use the same arguments as export_projection.py. No numerical sampling.
"""
import json
import sys
from pathlib import Path

directory = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[2]/'lean'/'Four'
directory.mkdir(exist_ok=True, parents=True)
source = Path(sys.argv[2]) if len(sys.argv) > 2 else Path(__file__).with_name('w4cert.json')
db = json.loads(source.read_text())
assert len(db['rows']) == 1138 and len(db['columns']) == 373
rows = [[(i+1, n) for i,n in r if i < 240] for r in db['rows'][1132:]]
text = """import Four.W4IndependentData

/-! # Projections of the six operator rows from w4cert.json

As in W4IndependentRows the columns are numbered from one. The
coordinates beyond 240 are suppressed. The list of five-tuples is
computed again by the kernel, using the five elementary witnesses.
-/

namespace Four.WeightFour.Projection

def operatorRows : List Row := [
"""
out = []
for row in rows:
    parts = [','.join(f'({i},{n})' for i,n in row[j:j+7]) for j in range(0,len(row),7)]
    out.append('  [' + ',\n   '.join(parts) + ']')
text += ',\n'.join(out) + ']\n'
text += """
def tests (r : Row) : ℤ × ℤ × ℤ × ℤ × ℤ :=
  (evalRow witness187 r, evalRow witness190 r, evalRow witness192 r,
   evalRow witness239 r, evalRow witness240 r)

theorem operator_values : operatorRows.map tests =
    [(-8,-24,-8,-64,-192), (0,0,0,-384,-128), (0,0,0,-192,-64),
     (0,0,0,-384,-128), (-32,192,0,-256,-512), (-32,192,0,-256,-512)] := by
  decide +kernel

theorem operator_bounds {r : Row} (hr : r ∈ operatorRows) {t : ℕ × ℤ} (ht : t ∈ r) :
    1 ≤ t.1 ∧ t.1 ≤ 240 := by
  have h : operatorRows.all (fun s => s.all (fun z => decide (1 ≤ z.1 ∧ z.1 ≤ 240))) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h r hr) t ht)

end Four.WeightFour.Projection
"""
(directory/'W4IndependentSixData.lean').write_text(text)
