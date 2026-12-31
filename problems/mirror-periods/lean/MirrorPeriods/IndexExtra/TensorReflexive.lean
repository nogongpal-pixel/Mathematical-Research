module

public import MirrorPeriods.IndexExtra.TensorComparison

/-!
# The direct-image powers are reflexive tensor powers
-/

@[expose] public section
namespace MirrorPeriods.Index

variable {n k : ℕ} {S T U : Set (QuotientPoints n)}

/-- The sheaf bidual of the k-fold tensor power of the first canonical sheaf. -/
structure TensorBidual(S : Set (QuotientPoints n)) (k : ℕ) where
  app : ∀ T : Set (QuotientPoints n), QuotientOpen T → T ⊆ S →
    TensorDual T k → scalarRing T
  add : ∀ T hT hTS d e, app T hT hTS (d.add e) = app T hT hTS d + app T hT hTS e
  scale : ∀ T hT hTS c d, app T hT hTS (TensorDual.scale c d) = c * app T hT hTS d
  natural : ∀ T U hT hU hTS (hUT : U ⊆ T) (d : TensorDual T k),
    restrictScalar hUT (app T hT hTS d) =
      app U hU (hUT.trans hTS) (d.restrict hUT)

theorem TensorBidual.ext {B D : TensorBidual S k}
    (h : ∀ T hT hTS d, B.app T hT hTS d = D.app T hT hTS d) : B = D := by
  have he : B.app = D.app :=
    funext fun T => funext fun hT => funext fun ht => funext (h T hT ht)
  cases B
  cases D
  congr

noncomputable def TensorBidual.restrict (B : TensorBidual S k) (h : T ⊆ S) :
    TensorBidual T k where
  app U hU ht := B.app U hU (ht.trans h)
  add U hU ht := B.add U hU (ht.trans h)
  scale U hU ht := B.scale U hU (ht.trans h)
  natural _ _ hR hU hr hu := B.natural _ _ hR hU (hr.trans h) hu

noncomputable def TensorBidual.toPower (hn : 2 ≤ n) (B : TensorBidual S k) :
    PowerBidual S k where
  app T hT ht d := B.app T hT ht (d.toTensor hn)
  add T hT ht d e := B.add T hT ht (d.toTensor hn) (e.toTensor hn)
  scale T hT ht c d := B.scale T hT ht c (d.toTensor hn)
  natural T U hT hU ht hu d := B.natural T U hT hU ht hu (d.toTensor hn)

noncomputable def PowerBidual.toTensor (hn : 2 ≤ n) (B : PowerBidual S k) :
    TensorBidual S k where
  app T hT ht D := B.app T hT ht (D.untensor hn hT)
  add := by
    intro T hT ht D E
    simp only [untensor_add,B.add]
  scale := by
    intro T hT ht a D
    simp only [untensor_scale,B.scale]
  natural := by
    intro T U hT hU ht hu D
    exact (B.natural _ _ hT hU ht hu (D.untensor hn hT)).trans
      (congrArg (B.app _ hU _) (untensor_restrict hn hT hU hu D).symm)

noncomputable def bidualEquiv (hn : 2 ≤ n) (S : Set (QuotientPoints n)) (k : ℕ) :
    PowerBidual S k ≃ TensorBidual S k where
  toFun := PowerBidual.toTensor hn
  invFun := TensorBidual.toPower hn
  left_inv := by
    intro B
    apply PowerBidual.ext
    intro T hT ht d
    exact congrArg (B.app T hT ht) (tensor_left_inverse hn hT d)
  right_inv := by
    intro B
    apply TensorBidual.ext
    intro T hT ht D
    exact congrArg (B.app T hT ht) (tensor_inverse hn hT D)

/-- Canonical identification on every open of the quotient. -/
noncomputable def reflexivePower (hn : 2 ≤ n) (hS : QuotientOpen S) (k : ℕ) :
    powerModule S k ≃ TensorBidual S k :=
  (reflexiveEquiv hn hS k).trans (bidualEquiv hn S k)

theorem reflexivePower_add (hn : 2 ≤ n) (hS : QuotientOpen S) (f g : powerModule S k)
    (hT : QuotientOpen T) (ht : T ⊆ S) (D : TensorDual T k) :
    (reflexivePower hn hS k (f + g)).app T hT ht D =
      (reflexivePower hn hS k f).app T hT ht D +
      (reflexivePower hn hS k g).app T hT ht D :=
  bidualEval_add f g hT ht (D.untensor hn hT)

theorem reflexivePower_mul (hn : 2 ≤ n) (hS : QuotientOpen S) (a : scalarRing S)
    (f : powerModule S k) (hT : QuotientOpen T) (ht : T ⊆ S) (D : TensorDual T k) :
    (reflexivePower hn hS k (LinearMap.toSpanSingleton _ _ f a)).app T hT ht D =
      restrictScalar ht a * (reflexivePower hn hS k f).app T hT ht D :=
  bidualEval_mul a f hT ht (D.untensor hn hT)

theorem reflexivePower_natural (hn : 2 ≤ n) (hS : QuotientOpen S) (hT : QuotientOpen T)
    (ht : T ⊆ S) (f : powerModule S k) :
    (reflexivePower hn hS k f).restrict ht = reflexivePower hn hT k (restrictPower ht k f) :=
  rfl

/-- On decomposable tensors this identification is precisely evaluation. -/
theorem reflexivePower_on_product (hn : 2 ≤ n) (hS : QuotientOpen S) (f : FirstFactors S k)
    (hT : QuotientOpen T) (ht : T ⊆ S) (D : TensorDual T k) :
    (reflexivePower hn hS k (sectionProduct hn f)).app T hT ht D =
      D.app T hT Set.Subset.rfl (fun i => restrictPower ht 1 (f i)) := by
  exact congrArg (fun E : TensorDual T k =>
    E.app T hT Set.Subset.rfl (fun i => restrictPower ht 1 (f i))) (tensor_inverse hn hT D)

end MirrorPeriods.Index
