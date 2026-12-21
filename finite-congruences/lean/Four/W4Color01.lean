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

theorem component_01 (hp : 5 < p) (i : K) (hi : i^2 = -1) :
    algebraMap (ZMod p) K (ev (Wvec p) r1132 1) +
      i * algebraMap (ZMod p) K (ev (Wvec p) r1133 1) = 0 := by
  obtain ⟨ζ, hz, hpi, hζ⟩ := roots hp i hi
  have h := mobius hp (1 : K) (ζ : K) _ (at_root_ne hp hz) (tr_one (K := K) hp)
  dsimp only at h
  rw [add_pow_char, one_pow, hpi, at_root_ratio hp hz, expand_Y_03 hp hi hζ] at h
  rw [expand_Y_00 hp hi hζ, expand_Y_02 hp hi hζ,
    expand_G_0 hp hi hζ, short_J_zeta hp hi hζ, short_b_one hp hi hζ,
    expand_JL_1 hp hi hζ, short_P_one hp hi hζ, expand_JKJ_1 hp hi hζ,
    last_01 hp hi hζ] at h
  simp only [r1132, r1133, ev, Int.cast_zero, zero_mul, zero_add, add_zero, Nat.reduceMul,
    Nat.reduceAdd,
    wcol66, wcol68, wcol69, wcol71, wcol74, wcol76, wcol77, wcol79,
    wcol98, wcol100, wcol101, wcol103, wcol106, wcol108, wcol109, wcol111,
    wcol130, wcol135, wcol138, wcol143, wcol146, wcol151, wcol154, wcol159,
    wcol162, wcol167, wcol170, wcol175, wcol178, wcol183, wcol186, wcol191,
    wcol194, wcol196, wcol202, wcol204, wcol242, wcol244, wcol245, wcol247,
    wcol250, wcol252, wcol253, wcol255, wcol258, wcol260, wcol261, wcol263,
    wcol266, wcol268, wcol269, wcol271, wcol274, wcol276, wcol277, wcol279,
    wcol282, wcol284, wcol285, wcol287, wcol290, wcol292, wcol293, wcol295,
    wcol298, wcol300, wcol301, wcol303, wcol322, wcol324, wcol325, wcol327,
    wcol330, wcol332, wcol333, wcol335,
    map_add, map_mul, map_intCast, map_pow]
  push_cast
  linear_combination (norm := ring_nf) h
  simp only [hi]
  ring

end Four.WeightFour
end
