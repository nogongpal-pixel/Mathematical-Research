import Four.W4AtRoot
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

def aux11 (p : ℕ) [Fact p.Prime] : ZMod p :=
  (4) * Wvec p 82 +
  (-4) * Wvec p 84 +
  (4) * Wvec p 85 +
  (-4) * Wvec p 87 +
  (4) * Wvec p 90 +
  (-4) * Wvec p 92 +
  (4) * Wvec p 93 +
  (-4) * Wvec p 95 +
  (-4) * Wvec p 98 +
  (4) * Wvec p 100 +
  (4) * Wvec p 101 +
  (-4) * Wvec p 103 +
  (-4) * Wvec p 106 +
  (4) * Wvec p 108 +
  (4) * Wvec p 109 +
  (-4) * Wvec p 111 +
  (-4) * Wvec p 130 +
  (-4) * Wvec p 135 +
  (-4) * Wvec p 138 +
  (-4) * Wvec p 143 +
  (-4) * Wvec p 146 +
  (4) * Wvec p 151 +
  (-4) * Wvec p 154 +
  (4) * Wvec p 159 +
  (4) * Wvec p 162 +
  (4) * Wvec p 167 +
  (4) * Wvec p 170 +
  (4) * Wvec p 175 +
  (4) * Wvec p 178 +
  (-4) * Wvec p 183 +
  (4) * Wvec p 186 +
  (-4) * Wvec p 191 +
  (4) * Wvec p 197 +
  (-4) * Wvec p 199 +
  (-4) * Wvec p 202 +
  (4) * Wvec p 204 +
  (8) * Wvec p 258 +
  (8) * Wvec p 260 +
  (8) * Wvec p 261 +
  (8) * Wvec p 263 +
  (8) * Wvec p 266 +
  (8) * Wvec p 268 +
  (8) * Wvec p 269 +
  (8) * Wvec p 271 +
  (-8) * Wvec p 290 +
  (-8) * Wvec p 292 +
  (-8) * Wvec p 293 +
  (-8) * Wvec p 295 +
  (-8) * Wvec p 298 +
  (-8) * Wvec p 300 +
  (-8) * Wvec p 301 +
  (-8) * Wvec p 303 +
  (-4) * Wvec p 306 +
  (4) * Wvec p 308 +
  (-4) * Wvec p 309 +
  (4) * Wvec p 311 +
  (-4) * Wvec p 314 +
  (4) * Wvec p 316 +
  (-4) * Wvec p 317 +
  (4) * Wvec p 319 +
  (-24) * Wvec p 325 +
  (24) * Wvec p 327 +
  (-24) * Wvec p 333 +
  (24) * Wvec p 335 +
  (8) * Wvec p 338 +
  (-8) * Wvec p 340 +
  (8) * Wvec p 346 +
  (-8) * Wvec p 348

theorem component_11 (hp : 5 < p) (i : K) (hi : i^2 = -1) :
    algebraMap (ZMod p) K (ev (Wvec p) r1136 1) +
      i * algebraMap (ZMod p) K (aux11 p) = 0 := by
  obtain ⟨ζ, hz, hpi, hζ⟩ := roots hp i hi
  have h := mobius hp (ζ : K) (ζ : K) _ (at_root_ne hp hz) (tr_z hp i ζ hi hz hpi)
  dsimp only at h
  rw [add_pow_char, one_pow, hpi, at_root_ratio hp hz, expand_Y_13 hp hi hζ] at h
  rw [expand_Y_10 hp hi hζ, expand_Y_12 hp hi hζ,
    expand_G_1 hp hi hζ, short_J_zeta hp hi hζ, short_b_zeta hp hi hζ,
    expand_JL_1 hp hi hζ, short_P_zeta hp hi hζ, expand_JKJ_1 hp hi hζ,
    last_11 hp hi hζ] at h
  simp only [r1136, aux11, ev, Int.cast_zero, zero_mul, zero_add, add_zero, Nat.reduceMul,
    Nat.reduceAdd,
    wcol82, wcol84, wcol85, wcol87, wcol90, wcol92, wcol93, wcol95,
    wcol98, wcol100, wcol101, wcol103, wcol106, wcol108, wcol109, wcol111,
    wcol130, wcol135, wcol138, wcol143, wcol146, wcol151, wcol154, wcol159,
    wcol162, wcol167, wcol170, wcol175, wcol178, wcol183, wcol186, wcol191,
    wcol197, wcol199, wcol202, wcol204, wcol242, wcol244, wcol245, wcol247,
    wcol250, wcol252, wcol253, wcol255, wcol258, wcol260, wcol261, wcol263,
    wcol266, wcol268, wcol269, wcol271, wcol274, wcol276, wcol277, wcol279,
    wcol282, wcol284, wcol285, wcol287, wcol290, wcol292, wcol293, wcol295,
    wcol298, wcol300, wcol301, wcol303, wcol306, wcol308, wcol309, wcol311,
    wcol314, wcol316, wcol317, wcol319, wcol322, wcol324, wcol325, wcol327,
    wcol330, wcol332, wcol333, wcol335, wcol338, wcol340, wcol346, wcol348,
    map_add, map_mul, map_neg, map_intCast, map_pow, map_ofNat]
  push_cast
  linear_combination (norm := ring_nf) h
  simp only [hi]
  ring

end Four.WeightFour
end
