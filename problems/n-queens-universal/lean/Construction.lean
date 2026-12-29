import Conditions

/-! The induction reduces the order parameter k to a smaller b.
    The only finite inputs are checked in Seeds.lean. -/
namespace Queens

def cap (k : Nat) : Nat := 3*k + k/6

def Realized (k M : Nat) : Prop :=
  ∃ ps : List Edge, ps.length = k ∧
    (∀ p ∈ ps, Valid k p ∧ p.1+p.2 ≤ M) ∧ ps.Pairwise Compatible

def TailClaim : Prop :=
  ∀ b h : Nat, b ≤ h → h ≤ 4*b → (2*h+1)%3 ≠ 0 →
    ∃ ts : List Edge, ts.length = 2*h+1 ∧
      (∀ p ∈ ts, Valid (b+(2*h+1)) p ∧ 2*b < p.1 ∧ h < p.2-p.1 ∧
        p.1+p.2 ≤ 4*b+3*(2*h+1)) ∧ ts.Pairwise Compatible

private def top (k : Nat) := (4*(k-1))/9

def height (k : Nat) : Nat :=
  let t := top k
  if t%3 = 1 then t-1 else t

private theorem near_top (k : Nat) :
    height k ≤ top k ∧ top k ≤ height k + 1 ∧ (2*height k+1)%3 ≠ 0 := by
  simp only [height]
  split <;> omega

theorem pick (k : Nat) (hk : 160 ≤ k) :
    ∃ b h : Nat, 4 ≤ b ∧ b < k ∧ k = b+(2*h+1) ∧ b ≤ h ∧ cap b ≤ h ∧
      h ≤ 4*b ∧ (2*h+1)%3 ≠ 0 ∧ 4*b+3*(2*h+1) ≤ cap k :=
  ⟨k - (2*height k+1), height k,
    (fun (bounds : height k ≤ top k ∧ top k ≤ height k + 1 ∧ (2*height k+1)%3 ≠ 0) => by
      simp only [top, cap] at *
      omega) (near_top k)⟩

theorem extend (tails : TailClaim) {k b h M : Nat} (seed : Realized b M)
    (eq : k = b+(2*h+1)) (lo : b ≤ h) (fit : M ≤ h) (hi : h ≤ 4*b)
    (mod3 : (2*h+1)%3 ≠ 0) (bound : 4*b+3*(2*h+1) ≤ cap k) :
    Realized k (cap k) :=
  seed.elim fun ps ⟨len, valid, ok⟩ =>
  (tails b h lo hi mod3).elim fun ts ⟨sz, out, compatible⟩ =>
  ⟨ps ++ ts, by simp only [List.length_append, len, sz, eq],
    fun p hp => (List.mem_append.mp hp).elim
      (fun ha => (valid p ha).elim fun vp small =>
        ⟨⟨vp.1, vp.2.1, Nat.le_trans vp.2.2 (by omega)⟩, by omega⟩)
      (fun ht => (out p ht).elim fun vp more =>
        ⟨eq.symm ▸ vp, Nat.le_trans more.2.2 bound⟩),
    List.pairwise_append.mpr ⟨ok, compatible, fun p hp q hq =>
      (valid p hp).elim fun vp small =>
      (out q hq).elim fun vq more => by
        unfold Valid at vp vq
        unfold Compatible <;> omega⟩⟩

theorem allOrders (tails : TailClaim)
    (small : ∀ k : Nat, 4 ≤ k → k < 160 → Realized k (cap k))
    (k : Nat) (hk : 4 ≤ k) : Realized k (cap k) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    exact if hs : k < 160 then small k hk hs else
      (pick k (Nat.le_of_not_lt hs)).elim fun b hb =>
        hb.elim fun h ⟨base, lt, eq, lo, fit, hi, mod3, bound⟩ =>
          extend tails (ih b lt base) eq lo fit hi mod3 bound

end Queens
