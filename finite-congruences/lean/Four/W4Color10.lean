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

def aux10 (p : ℕ) [Fact p.Prime] : ZMod p :=
  (-4) * Wvec p 82 +
  (-4) * Wvec p 84 +
  (4) * Wvec p 85 +
  (4) * Wvec p 87 +
  (-4) * Wvec p 90 +
  (-4) * Wvec p 92 +
  (4) * Wvec p 93 +
  (4) * Wvec p 95 +
  (4) * Wvec p 98 +
  (4) * Wvec p 100 +
  (-4) * Wvec p 101 +
  (-4) * Wvec p 103 +
  (4) * Wvec p 106 +
  (4) * Wvec p 108 +
  (-4) * Wvec p 109 +
  (-4) * Wvec p 111 +
  (-4) * Wvec p 130 +
  (-4) * Wvec p 132 +
  (-4) * Wvec p 138 +
  (-4) * Wvec p 140 +
  (4) * Wvec p 162 +
  (4) * Wvec p 164 +
  (4) * Wvec p 170 +
  (4) * Wvec p 172 +
  (4) * Wvec p 197 +
  (4) * Wvec p 199 +
  (4) * Wvec p 202 +
  (4) * Wvec p 204 +
  (16) * Wvec p 242 +
  (16) * Wvec p 244 +
  (16) * Wvec p 245 +
  (16) * Wvec p 247 +
  (16) * Wvec p 250 +
  (16) * Wvec p 252 +
  (16) * Wvec p 253 +
  (16) * Wvec p 255 +
  (-16) * Wvec p 274 +
  (-16) * Wvec p 276 +
  (-16) * Wvec p 277 +
  (-16) * Wvec p 279 +
  (-16) * Wvec p 282 +
  (-16) * Wvec p 284 +
  (-16) * Wvec p 285 +
  (-16) * Wvec p 287 +
  (4) * Wvec p 306 +
  (4) * Wvec p 308 +
  (4) * Wvec p 309 +
  (4) * Wvec p 311 +
  (4) * Wvec p 314 +
  (4) * Wvec p 316 +
  (4) * Wvec p 317 +
  (4) * Wvec p 319 +
  (-8) * Wvec p 338 +
  (-8) * Wvec p 340 +
  (-8) * Wvec p 346 +
  (-8) * Wvec p 348

theorem component_10 (hp : 5 < p) (i : K) (hi : i^2 = -1) :
    algebraMap (ZMod p) K (ev (Wvec p) r1134 1) +
      i * algebraMap (ZMod p) K (aux10 p) = 0 := by
  obtain ⟨ζ, hz, hpi, hζ⟩ := roots hp i hi
  have h := mobius hp (ζ : K) (1 : K) _ (by rw [one_add_one_eq_two]; exact two_ne hp) (tr_z hp i ζ hi hz hpi)
  dsimp only at h
  rw [sub_self, zero_div, pt_zero_kk hp, mul_zero, one_pow, one_mul] at h
  rw [expand_Y_10 hp hi hζ, expand_Y_12 hp hi hζ,
    expand_G_1 hp hi hζ, short_J_one hp hi hζ, short_b_zeta hp hi hζ,
    expand_JL_0 hp hi hζ, short_P_zeta hp hi hζ, expand_JKJ_0 hp hi hζ,
    last_10 hp hi hζ] at h
  simp only [r1134, aux10, ev, Int.cast_zero, zero_mul, zero_add, add_zero, Nat.reduceMul,
    Nat.reduceAdd,
    wcol82, wcol84, wcol85, wcol87, wcol90, wcol92, wcol93, wcol95,
    wcol98, wcol100, wcol101, wcol103, wcol106, wcol108, wcol109, wcol111,
    wcol130, wcol132, wcol138, wcol140, wcol146, wcol148, wcol154, wcol156,
    wcol162, wcol164, wcol170, wcol172, wcol178, wcol180, wcol186, wcol188,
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

end Four.WeightFour
end
