"""Generate three fourth-root evaluations of the change of variable.

Each evaluation yields two component equations over the prime field.
Use --check to compare the generated proofs against their Lean modules.
"""
from pathlib import Path
import json
import sys

here = Path(__file__).resolve().parent
out = here.parents[1] / 'lean' / 'Four'
data = json.loads((here / 'w4cert.json').read_text())
head="""import Four.W4AtRoot
import Four.W4Last
import Four.W4OrdColumns

/-! A component of the polynomial identity in the fourth-root extension.
Column numbers refer to the one-based table in Four.Linear. -/
noncomputable section
namespace Four.WeightFour
open Four.Arithmetic Four.Linear
variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]

set_option maxHeartbeats 18000000
set_option maxRecDepth 8192
"""
for pair,j in [('01',1132),('10',1134),('11',1136)]:
    c,z=pair
    cr='1' if c=='0' else 'ζ'
    zr='1' if z=='0' else 'ζ'
    imag = 'ev (Wvec p) r1133 1' if c=='0' else 'aux'+pair+' p'
    code=head
    if c=='1':
        code+=f"""
def aux{pair} (p : ℕ) [Fact p.Prime] : ZMod p :=
  """+' +\n  '.join(f"({t}) * Wvec p {k+1}" for k,t in data['rows'][j+1])+'\n'
    hφ='(tr_one (K := K) hp)' if c=='0' else '(tr_z hp i ζ hi hz hpi)'
    hn='(at_root_ne hp hz)' if z=='1' else '(by rw [one_add_one_eq_two]; exact two_ne hp)'
    code+=f"""
theorem component_{pair} (hp : 5 < p) (i : K) (hi : i^2 = -1) :
    algebraMap (ZMod p) K (ev (Wvec p) r{j} 1) +
      i * algebraMap (ZMod p) K ({imag}) = 0 := by
  obtain ⟨ζ, hz, hpi, hζ⟩ := roots hp i hi
  have h := mobius hp ({cr} : K) ({zr} : K) _ {hn} {hφ}
  dsimp only at h
"""
    if z=='1':
        code+="  rw [add_pow_char, one_pow, hpi, at_root_ratio hp hz, expand_Y_"+c+"3 hp hi hζ] at h\n"
    else:
        code+="  rw [sub_self, zero_div, pt_zero_kk hp, mul_zero, one_pow, one_mul] at h\n"
    code+=f"""  rw [expand_Y_{c}0 hp hi hζ, expand_Y_{c}2 hp hi hζ,
    expand_G_{c} hp hi hζ, short_J_{'zeta' if z=='1' else 'one'} hp hi hζ, short_b_{'zeta' if c=='1' else 'one'} hp hi hζ,
    expand_JL_{z} hp hi hζ, short_P_{'zeta' if c=='1' else 'one'} hp hi hζ, expand_JKJ_{z} hp hi hζ,
    last_{pair} hp hi hζ] at h
  simp only [r{j}, {'r1133' if c=='0' else 'aux'+pair}, ev, Int.cast_zero, zero_mul, zero_add, add_zero, Nat.reduceMul,
    Nat.reduceAdd,\n"""
    cols=sorted(set(k+1 for k,v in data['rows'][j]+data['rows'][j+1]))
    code+='\n'.join('    '+', '.join('wcol'+str(k) for k in cols[t:t+8])+',' for t in range(0,len(cols),8))
    casts = "map_mul, map_intCast, map_pow" if c == "0" else "map_mul, map_neg, map_intCast, map_pow, map_ofNat"
    code+=f"""
    map_add, {casts}]
  push_cast
  linear_combination (norm := ring_nf) h
"""
    if z == "1":
        code+="  simp only [hi]\n  ring\n"
    code+="""
end Four.WeightFour
end
"""
    path = out / f'W4Color{pair}.lean'
    if '--check' in sys.argv:
        if path.read_text() != code:
            raise SystemExit(f"Check failed: {path}")
        print(f"Checked {path.name}")
    else:
        path.write_text(code)
