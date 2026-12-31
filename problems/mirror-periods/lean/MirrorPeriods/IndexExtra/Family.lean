module

public import MirrorPeriods.IndexExtra.Words
public import MirrorPeriods.IndexExtra.ShortRelation

/-!
# Common-denominator family and a bounded annihilating combination
-/

@[expose] public section
namespace MirrorPeriods.Index

open Polynomial

def spanA (k : ℕ) := 8*2^k

abbrev Family (k : ℕ) := Fin (spanA k) × Fin (spanA k) × Word k

def value {k : ℕ} (p d : ℤ) (f : Word k → ℤ) (i : Family k) : ℤ :=
  p^i.1.val * d^i.2.1.val * f i.2.2

def orbitValue (e R k : ℕ) : Family k → ℤ :=
  let v := stage e R (2*k)
  value v.P (deltaP v) (wordProd (bitP e R) (2*k) k)

noncomputable def filled (p q : ℤ[X]) (a i : ℕ) := p^i * q^(a-i)

noncomputable def numerator (c : ℤ) (e k : ℕ) (i : Family k) : ℤ[X] :=
  let f := fraction c e (2*k)
  filled f.p f.den (spanA k) i.1.val *
    filled (f.p-f.g) f.den (spanA k) i.2.1.val *
    wordProd (bitPoly c e) (2*k) k i.2.2

def budget (k : ℕ) := 1024*(3*k+1)*(2^k)^3

variable {e R k W L a i : ℕ} {c h : ℤ}

theorem card_family (k : ℕ) : Fintype.card (Family k) = 64*(2^k)^3 := by
  unfold Family Word
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_bool, spanA]
  ring

theorem Weight.filled {p q : ℤ[X]} (hp : Weight W L p) (hq : Weight W L q)
    (hi : i ≤ a) : Weight W (L*a) (filled p q a i) := by
  have hs := (hp.pow i).mul (hq.pow (a-i))
  rw [← mul_add, Nat.add_sub_of_le hi] at hs
  exact hs

theorem family_cost (k : ℕ) :
    2^(2*k)*spanA k + 2^(2*k)*spanA k + wordCost (2*k) k ≤ 18*(2^k)^3 := by
  unfold wordCost spanA
  rw [mul_comm 2 k,pow_mul]
  refine (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le (2^k) 1)) _).trans ?_
  apply le_of_eq; ring

theorem numerator_weight (hc : |c| ≤ 8) (he : e ≤ 2) (i : Family k) :
    Weight (rate (3*k)) (18*(2^k)^3) (numerator c e k i) := by
  obtain ⟨hp,hd,hq⟩ := fraction_weight hc he (show 2*k ≤ 3*k by omega)
  apply Weight.mono _ (family_cost k)
  exact ((hp.filled hq i.1.isLt.le).mul (hd.filled hq i.2.1.isLt.le)).mul
    (word_weight hc he (by omega) i.2.2)

theorem numerator_relation (k : ℕ) (hc : |c| ≤ 8) (he : e ≤ 2) :
    ∃ a : Family k → ℤ, (∑ i, C (a i) * numerator c e k i) = 0 ∧ (∃ i, a i ≠ 0) ∧
      ∑ i, |a i| ≤ 2^(4*budget k+6) := by
  have hw := numerator_weight (k := k) hc he
  have h1 : 1 ≤ (2^k:ℕ)^3 := one_le_pow₀ (one_le_pow₀ (by decide))
  apply short_relation (D := 36*(2^k)^3+1)
  · rw [card_family]
    apply le_trans _ Nat.lt_two_pow_self.le
    unfold budget
    nlinarith
  · intro i
    apply (hw i).size.mono
    unfold budget rate
    nlinarith
  · exact fun i => by have := (hw i).degree; omega
  rw [card_family]
  omega

theorem binary_auxiliary (hc : |c| ≤ 8) (he : e ≤ 2) (k : ℕ) :
    ∃ a : Family k → ℤ, (∃ i, a i ≠ 0) ∧ ∑ i, |a i| ≤ 2^(4*budget k+6) ∧
      ∀ {R : ℕ} {h : ℤ}, 3*k ≤ R → h ∣ c*(exactState e R).P+1 →
      h ∣ charge (syl e) (exactState e R) * (exactState e R).g - 1 →
      h ∣ ∑ i, a i * orbitValue e R k i := by
  obtain ⟨a, hz, hn, hb⟩ := numerator_relation k hc he
  refine ⟨a,hn,hb,?_⟩
  intro R h hR hp hg
  have hst := represents_stage hp hg (show 2*k ≤ R by omega)
  have hw := word_unit hp hg (show 2*k+k ≤ R by omega)
  have hd := (hst.unit.pow (spanA k)).mul (hst.unit.pow (spanA k))
  apply eval_relation hz (hd.mul hw)
  intro i
  have hdif := hst.p.sub hst.g
  rw [← eval_sub, ← mul_sub] at hdif
  have hm := (mod_fill hst.p i.1.isLt.le).mul (mod_fill hdif i.2.1.isLt.le)
  have hmw := hm.mul (word_eval hp hg (show 2*k+k ≤ R by omega) i.2.2)
  simp only [numerator, eval_mul, orbitValue, value, deltaP]
  apply hmw.trans
  unfold Int.ModEq
  congr 1
  ring

end MirrorPeriods.Index
