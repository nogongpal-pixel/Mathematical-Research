module

public import MirrorPeriods.TrianglesExtra.Move

/-!
# Integer-weight filtrations at an oriented boundary point
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Triangles.ZM

variable {n m u v : V} {f g : LP} {a b i j : ℤ} {h : LP} {p c d : ℤ} {q t : ℤ}

theorem Jet.zero (n : V) (p a : ℤ) : Jet n p a 0 := by
  intro j
  rw [map_zero]
  exact Vanish.zero _ _

theorem Jet.mono (hf : Jet n p a f) (he : b ≤ a) : Jet n p b f := by
  exact fun i => (hf i).mono (by omega)

theorem Jet.add (hf : Jet n p a f) (hg : Jet n p a g) : Jet n p a (f+g) := by
  intro j
  rw [map_add]
  exact (hf j).add (hg j)

theorem Jet.sub (hf : Jet n p a f) (hg : Jet n p a g) : Jet n p a (f-g) := by
  intro j
  rw [map_sub]
  exact dvd_sub (hf j) (hg j)

theorem Jet.smul (hf : Jet n p a f) (z : ℂ) : Jet n p a (z • f) := by
  intro j
  rw [map_smul]
  obtain ⟨k,hk⟩ := hf j
  exact ⟨z • k,by rw [hk,mul_smul_comm]⟩

theorem Jet.sum {ι : Type*} {u : ι → LP} {s : Finset ι}
    (hs : ∀ i ∈ s, Jet n p a (u i)) : Jet n p a (∑ i ∈ s, u i) := by
  intro j
  rw [map_sum]
  exact dvd_sum fun i hi => hs i hi j

theorem Jet.mul (hf : Jet n p a f) (hg : Jet n p b g) : Jet n p (a+b) (f*g) := by
  intro j
  rw [layer_mul]
  refine dvd_sum ?_
  intro i _
  rw [show a+b-p*j = a-p*i+(b-p*(j-i)) by ring]
  exact (hf i).mul (hg (j-i))

theorem jet_zero_slope : Jet n 0 t f ↔ Vanish n t f := by
  simp only [Jet,zero_mul,sub_zero]
  exact vanish_layers.symm

theorem jet_opposite : Jet (-n) p t f ↔ Jet n (-p) t f := by
  constructor
  · intro h i
    simpa [cut_neg,vanish_neg] using h (-i)
  intro h i
  simpa [cut_neg,vanish_neg] using h (-i)

theorem Level.jet (hl : Level n a f) (h : Vanish n (t-p*a) f) : Jet n p t f := by
  intro j
  by_cases he : j = a
  · subst j; rwa [hl.cut_eq]
  rw [hl.other he]
  exact Vanish.zero _ _

theorem level_jet (hl : Level n a f) (p : ℤ) : Jet n p (p*a) f := by
  exact hl.jet (Vanish.nonpos (by omega) _ _)

theorem jet_mon (n u : V) (p : ℤ) : Jet n p (p*height n u) (mon u) := by
  exact level_jet (level_mon _ _) p

theorem jet_one (n : V) (p : ℤ) : Jet n p 0 1 := by
  simpa using jet_mon n 0 p

theorem jet_bin (n : V) (p : ℤ) : Jet n p 1 (bin n) := by
  apply (level_bin n).jet
  simp [Vanish]

theorem Jet.pow (hf : Jet n p a f) (k : ℕ) : Jet n p (k*a) (f^k) := by
  induction k with
  | zero => simpa using jet_one n p
  | succ k ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul hf

theorem low.jet (hl : low n a f) (hp : 0 ≤ p) : Jet n p (p*a) f := by
  intro j
  by_cases h : j < a
  · rw [hl _ h]; exact Vanish.zero _ _
  exact Vanish.nonpos (sub_nonpos.mpr (mul_le_mul_of_nonneg_left (by omega) hp)) _ _

theorem Jet.step (hf : Jet n p t f) (hl : low n a f) (hq : 0 ≤ q) :
    Jet n (p+q) (t+q*a) f := by
  intro j
  by_cases h : j < a
  · rw [hl _ h]; exact Vanish.zero _ _
  apply (hf j).mono
  rw [add_mul]
  linarith only [mul_le_mul_of_nonneg_left (show a ≤ j by omega) hq]

theorem Jet.cancel_one_add (hp : 0 ≤ p) (hh : Jet m p 1 h)
    (hf : Jet m p t ((1+h)*f)) : Jet m p t f := by
  have main (k : ℕ) : Jet m p (t-k) f → Jet m p t f := by
    induction k
    · simp
    case succ k ih =>
      intro hk
      apply ih
      have hg := (hh.mul hk).mono (b := t-k) (by omega)
      have he := (hf.mono (b := t-k) (by omega)).sub hg
      simpa [add_mul] using he
  apply main (t-p*H m f).toNat
  exact ((low_H m f).jet hp).mono (by omega)

theorem jet_cancel (hm : 0 < det m n) (hp : 0 < p) :
    Jet m p t (bin n*f) ↔ Jet m p t f := by
  have hh : Jet m p 1 (mon (tan n)) := (jet_mon _ _ _).mono (by
    rw [height_tan]; have := mul_pos hp hm; omega)
  refine ⟨Jet.cancel_one_add hp.le hh,fun h => ?_⟩
  rw [bin,add_mul,one_mul]
  exact h.add ((hh.mul h).mono (by omega))

theorem jet_cancel_pow (hm : 0 < det m n) (hp : 0 < p) (k : ℕ) :
    Jet m p t (bin n^k*f) ↔ Jet m p t f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc,jet_cancel hm hp,ih]

theorem Scale.transverse (hm : 0 < det m n) (hp : 0 < p) (h : Scale n c f g) :
    Jet m p t f ↔ Jet m p t g := by
  rw [← jet_cancel_pow hm hp c.toNat, h.signed, jet_cancel_pow hm hp]

theorem jet_cut (h : Jet n p t f) (j : ℤ) : Jet n p t (cut n j f) := by
  exact (cut_level _ _ _).jet (h _)

theorem Jet.split (h : Jet n p t f) (j : ℤ) :
    ∃ k : ℕ, ∃ u, (k:ℤ) + p*j ≥ t ∧ Level n j u ∧ cut n j f = bin n^k * u := by
  obtain ⟨z,hz⟩ := h j
  let k := (t-p*j).toNat
  refine ⟨k,cut n j z,by dsimp [k]; omega,cut_level _ _ _,?_⟩
  have he := (cut_level n j f).cut_eq.symm
  exact he.trans (by rw [hz,cut_mul ((level_bin n).pow _),sub_zero])

end MirrorPeriods.Triangles.ZM
