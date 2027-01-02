/-
Model ID: GPT-6 (exact ID unavailable)
The quotient by inertia is infinite cyclic in the cyclotomic
model. The sign of the degree is fixed by geometric Frobenius.
-/
import CubicWeil
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

noncomputable section
namespace BKN.Five.Local
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 150000

lemma iter_frob (d : ℕ) (hd : ¬ 5 ∣ d) (x : L) (h : x ^ d = 1) (n : ℕ) :
    (Fr ^ n) x = x ^ (5 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ (5:ℕ), pow_mul]
    change Fr ((Fr^n) x) = _
    exact (arithmetic d hd _ (power_preserved (Fr^n) h)).trans (congrArg (· ^ 5) ih)

lemma infinite_order {n : ℕ} (hn : n ≠ 0) : Fr^n ∉ inertia := by
  intro h
  let m := 5^n+1
  have hm : ¬ 5 ∣ m := fun hd => (by decide : ¬ 5 ∣ 1) ((Nat.dvd_add_right (dvd_pow_self 5 hn)).mp hd)
  haveI : NeZero m := ⟨Nat.succ_ne_zero _⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot L m
  have e : ζ^(5^n) = ζ^1 := (iter_frob m hm ζ hζ.pow_eq_one n).symm.trans ((h m hm ζ hζ.pow_eq_one).trans (pow_one _).symm)
  have hh : 1 < 5^n := Nat.one_lt_pow hn (by decide)
  exact hh.ne (hζ.pow_inj (Nat.lt_succ_self _) (Nat.lt_succ_of_lt hh) e).symm

abbrev Unram := Γ ⧸ inertia
def projection : Γ →* Unram := QuotientGroup.mk' inertia

theorem infinite_z {n : ℤ} (h : projection Fr ^ n = 1) : n = 0 := by
  rw [← map_zpow] at h
  have he := (QuotientGroup.eq_one_iff (N := inertia) _).mp h
  cases n
  · rename_i m
    rw [Int.ofNat_eq_natCast,zpow_natCast] at he
    have : m = 0 := by_contra fun hn => infinite_order hn he
    exact congrArg Int.ofNat this
  rename_i m
  rw [zpow_negSucc,inertia.inv_mem_iff] at he
  exact False.elim (infinite_order (Nat.succ_ne_zero _) he)

lemma choose_power (w : W) : ∃ n : ℤ, projection w.val = projection Fr ^ n := by
  have hw : w.val ∈ (↑(inertia ⊔ Subgroup.zpowers Fr) : Set Γ) := w.property
  rw [Subgroup.normal_mul] at hw
  obtain ⟨i,hi,g,hg,e⟩ := Set.mem_mul.mp hw
  obtain ⟨n,rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
  have he : projection i = 1 := (QuotientGroup.eq_one_iff i).mpr hi
  exact ⟨n, by rw [← e,map_mul,he,one_mul,map_zpow]⟩

def power (w : W) : ℤ := (choose_power w).choose
lemma power_spec (w : W) : projection w.val = projection Fr ^ power w :=
  (choose_power w).choose_spec

lemma power_eq {w : W} {n : ℤ} (h : projection w.val = projection Fr ^ n) :
    power w = n := by
  apply sub_eq_zero.mp
  apply infinite_z
  rw [zpow_sub,← power_spec,h,mul_inv_cancel]

theorem power_mul (w u : W) : power (w*u) = power w + power u := by
  apply power_eq
  change projection (w.val*u.val) = _
  rw [map_mul,power_spec w,power_spec u,zpow_add]

theorem power_inertia (w : W) : power w = 0 ↔ w ∈ I :=
  ⟨fun h => (QuotientGroup.eq_one_iff (N := inertia) w.val).mp
    ((power_spec w).trans ((congrArg (projection Fr ^ ·) h).trans (zpow_zero _))),
   fun hw => power_eq (((QuotientGroup.eq_one_iff (N := inertia) w.val).mpr hw).trans (zpow_zero _).symm)⟩

lemma power_arithmetic : power frobenius = 1 :=
  power_eq (zpow_one (projection Fr)).symm

theorem power_geometric : power geometric = -1 := by
  have h := power_mul frobenius geometric
  rw [power_arithmetic,geometric,mul_inv_cancel,(power_inertia _).mpr I.one_mem] at h
  change power frobenius⁻¹ = -1
  omega

def cyclo : W →* Rˣ :=
  ((cyclotomicCharacter L 5).comp (MulSemiringAction.toRingAut Γ L)).comp W.subtype

theorem on_fifth (w : W) {n : ℕ} (x : L) (h : x^(5^n) = 1) :
    w.val x = x ^ ((cyclo w).val.toZModPow n).val :=
  cyclotomicCharacter.spec 5 (w.val.toRingEquiv) x h

def asUnit : W →* Fˣ :=
  (Units.map PadicInt.Coe.ringHom.toMonoidHom).comp cyclo

lemma norm_unit (w : W) : ‖(asUnit w:F)‖ = 1 :=
  PadicInt.norm_def.symm.trans (PadicInt.isUnit_iff.mp (cyclo w).isUnit)

end BKN.Five.Local
#print axioms BKN.Five.Local.infinite_z
#print axioms BKN.Five.Local.power_mul
#print axioms BKN.Five.Local.power_inertia
#print axioms BKN.Five.Local.power_geometric
#print axioms BKN.Five.Local.on_fifth
#print axioms BKN.Five.Local.norm_unit
