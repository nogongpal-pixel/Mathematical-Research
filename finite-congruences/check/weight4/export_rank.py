"""Generate and verify the sparse elimination schedule for the 240-column projection.

These are candidate combinations only. Lean computes all of them again
over the integers, checks all pivots and verifies coverage of the columns.
Use --check to compare the generated Lean source with the current file.
"""
from collections import Counter
from math import gcd
from pathlib import Path
import json
import sys

folder = Path(__file__).resolve().parent
source = folder / "w4cert.json"
output = folder.parents[1] / "lean" / "Four" / "W4RankOrd.lean"
ordinary = json.loads(source.read_text())["rows"][:1132]
rows = {r: {i+1: c for i, c in xs if i < 240} for r, xs in enumerate(ordinary)}


def add(x, y, a, b):
    z = {k: v*a for k, v in x.items()}
    for k, v in y.items():
        u = z.get(k, 0) + v*b
        if u:
            z[k] = u
        else:
            z.pop(k, None)
    return z


def eliminate(lo, hi, free, priority):
    # Keep the expansion of each remaining row in the original rows.
    rr = {r: {k: v for k, v in vec.items() if k <= hi and k not in free}
          for r, vec in rows.items() if vec and min(vec) >= lo}
    rr = {r: vec for r, vec in rr.items() if vec}
    raw = {r: {r: 1} for r in rr}
    saved = []
    while rr:
        counts = Counter(k for vec in rr.values() for k in vec)

        def score(r, i):
            # Limit fill-in and the size of the kernel proof.
            n, m, t, c = len(rr[r]), len(raw[r]), counts[i], abs(rr[r][i])
            a = c
            while a % 2 == 0:
                a //= 2
            while a % 3 == 0:
                a //= 3
            if priority == "double":
                return (a != 1, m, n, c, t)
            return (a != 1, (m+n-2)**5 * t**2, m+n, c, t)

        r, i = min(((r, i) for r in rr for i in rr[r]), key=lambda e: score(*e))
        vec, v = rr.pop(r), raw.pop(r)
        pivot = vec[i]
        saved.append((i, pivot, v))
        for s in list(rr):
            if i not in rr[s]:
                continue
            g = gcd(rr[s][i], pivot)
            a, b = pivot // g, -rr[s][i] // g
            rr[s] = add(rr[s], vec, a, b)
            if not rr[s]:
                del rr[s], raw[s]
                continue
            raw[s] = add(raw[s], v, a, b)
            g = gcd(*raw[s].values())
            if g > 1:
                rr[s] = {k: u//g for k, u in rr[s].items()}
                raw[s] = {k: u//g for k, u in raw[s].items()}
    return saved


def steps(params):
    out = []
    for i, pivot, comb in reversed(eliminate(*params)):
        k = abs(pivot).bit_length()-1
        assert abs(pivot) == 2**k
        sign = 1 if pivot > 0 else -1
        entries, line = [], ''
        for r, a in sorted(comb.items()):
            if len(line) > 71:
                entries.append(line)
                line = ''
            line += f'({r},{a*sign}),'
        entries.append(line[:-1])
        out.append(f'  ({i},{k},['+'\n    '.join(entries)+'])')
    return ',\n'.join(out)


header='''import Four.W4RankCore

/-! # Determination of all projected columns from five coordinates

The elementary double system needs only coordinates 239 and 240. Given
those, the elementary triple system needs only 187, 190 and 192. Every
step uses a pivot which is a signed power of two. The proof checks
each combination against the actual projected rows in W4IndependentRows.
-/
namespace Four.WeightFour.Projection
open Pivot
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {K : Type*} [Field K] {x : ℕ → K}

'''
doubles='''def doubleSteps : List Step := [
'''+steps((193,240,{239,240},"double"))+''']

theorem double_check : check [239,240] doubleSteps = true := by decide +kernel

theorem double_cover : covers 193 240 (result [239,240] doubleSteps) = true := by
  decide +kernel

theorem doubles_determined (h2 : (2:K) ≠ 0) (_h3 : (3:K) ≠ 0)
    (h : Holds x) (hd : x 239 = 0) (he : x 240 = 0) :
    ∀ i ∈ Finset.Icc 193 240, x i = 0 := by
  have hk : ZeroOn x [239,240] := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl|rfl
    · exact hd
    · exact he
  exact cover_sound (check_sound h2 h hk double_check) double_cover

'''
triples='''def tripleSteps : List Step := [
'''+steps((1,192,{187,190,192},"triple"))+''']

def tripleFree : List ℕ := 187 :: 190 :: 192 :: List.range' 193 48

theorem triple_check : check tripleFree tripleSteps = true := by decide +kernel

theorem triple_cover : covers 1 240 (result tripleFree tripleSteps) = true := by
  decide +kernel

theorem pivots_determined (h2 : (2:K) ≠ 0) (h3 : (3:K) ≠ 0) (h : Holds x)
    (ha : x 187 = 0) (hb : x 190 = 0) (hc : x 192 = 0) (hd : x 239 = 0) (he : x 240 = 0) :
    ∀ i ∈ Finset.Icc 1 240, x i = 0 := by
  have hk : ZeroOn x tripleFree := by
    intro i hi
    simp only [tripleFree, List.mem_cons, List.mem_range'_1] at hi
    rcases hi with rfl|rfl|rfl|hi
    · exact ha
    · exact hb
    · exact hc
    · exact doubles_determined h2 h3 h hd he i (Finset.mem_Icc.mpr (by omega))
  exact cover_sound (check_sound h2 h hk triple_check) triple_cover

'''
end='end Four.WeightFour.Projection\n'

if __name__ == "__main__":
    result = header + doubles + triples + end
    if "--check" in sys.argv:
        if output.read_text() != result:
            raise SystemExit(f"Check failed: {output}")
        print(f"Checked {output.name}")
    else:
        output.write_text(result)
