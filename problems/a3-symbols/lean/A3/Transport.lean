import A3.Space
import A3.Change

/-!
Changing the letter basis without changing weights. The definition of
physicalSpace only involves the original wedge test and its three allowed
first entries. Neither the word reduction nor its dimension enters here.
-/
namespace A3

open Alphabet

/-- The physical first-entry condition and all adjacent wedge conditions. -/
def physicalSpace (W : Submodule ℚ Mat) : Submodule ℚ (Word → ℚ) where
  carrier := {f | (∀ u v : Word, (fun i j => f (u ++ i :: j :: v)) ∈ W) ∧
    ∀ i : A3.Letter, 3 ≤ i.val → ∀ v : Word, f (i :: v) = 0}
  zero_mem' := ⟨fun _ _ => W.zero_mem, fun _ _ _ => rfl⟩
  add_mem' := fun hf hg => ⟨fun u v => W.add_mem (hf.1 u v) (hg.1 u v), fun i hi v =>
    (congrArg₂ (· + ·) (hf.2 i hi v) (hg.2 i hi v)).trans (add_zero _)⟩
  smul_mem' := fun a _ hf => ⟨fun u v => W.smul_mem a (hf.1 u v), fun i hi v =>
    (congrArg (a • ·) (hf.2 i hi v)).trans (smul_zero _)⟩

private abbrev Rows := A3.Letter → ((A3.Letter → ℚ) →ₗ[ℚ] ℚ)

private def forward : Rows := fun i =>
  { toFun := change i
    map_add' := fun x y => by fin_cases i <;> simp [change] <;> ring
    map_smul' := fun c x => by fin_cases i <;> simp [change] <;> ring }

private def backward : Rows := fun i =>
  { toFun := invChange i
    map_add' := fun x y => by fin_cases i <;> simp [invChange] <;> ring
    map_smul' := fun c x => by fin_cases i <;> simp [invChange] <;> ring }

private theorem row_sum (c : Rows) (i : A3.Letter) (x : A3.Letter → ℚ) :
    c i x = ∑ a, (c i (Pi.single a 1)) * x a :=
  let h : (∑ a, x a • (Pi.single a (1 : ℚ) : A3.Letter → ℚ)) = x :=
    funext (fun b => by simp [Finset.sum_apply, Pi.single_apply])
  (congrArg (c i) h.symm).trans ((map_sum ..).trans
    (Finset.sum_congr rfl (fun a _ => (map_smul ..).trans (mul_comm ..))))

private theorem row_mem (c : Rows) (i : A3.Letter) (W : Submodule ℚ Mat)
    (x : A3.Letter → Mat) (hx : ∀ a, x a ∈ W) :
    (fun j k => c i (fun a => x a j k)) ∈ W :=
  let h : (fun j k => c i (fun a => x a j k)) =
      ∑ a, (c i (Pi.single a 1)) • x a :=
    funext (fun j => funext (fun k => by simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using row_sum c i (fun a => x a j k)))
  h.symm ▸ W.sum_mem (fun a _ => W.smul_mem _ (hx a))

private theorem commute {α : Type} (c : Rows) (i : A3.Letter)
    (F : (α → ℚ) →ₗ[ℚ] ℚ) (x : A3.Letter → α → ℚ) :
    c i (fun a => F (x a)) = F (fun b => c i (fun a => x a b)) :=
  let h : (fun b => c i (fun a => x a b)) =
      ∑ a, (c i (Pi.single a 1)) • x a :=
    funext (fun b => by simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using row_sum c i (fun a => x a b))
  (row_sum ..).trans ((congrArg F h).trans ((map_sum ..).trans
    (Finset.sum_congr rfl (fun _ _ => map_smul ..)))).symm

private def trans2 (c : Rows) (x : Mat) : Mat :=
  fun i j => c i (fun a => c j (fun b => x a b))

private theorem inverse2 (c d : Rows) (h : ∀ i x, c i (fun a => d a x) = x i)
    (x : Mat) : trans2 c (trans2 d x) = x :=
  funext (fun i => funext (fun j =>
    (congrArg (c i) (funext (fun a =>
      (commute c j (d a) (fun b r => d b (x r))).trans
        (congrArg (d a) (funext (fun r => h j (x r))))))).trans (h i (fun r => x r j))))

private def matrixForward : Mat →ₗ[ℚ] Mat where
  toFun := trans2 forward
  map_add' x y := funext (fun i => funext (fun j =>
    (congrArg (forward i) (funext (fun a => map_add (forward j) (x a) (y a)))).trans
      (map_add (forward i) _ _)))
  map_smul' r x := funext (fun i => funext (fun j =>
    (congrArg (forward i) (funext (fun a => map_smul (forward j) r (x a)))).trans
      (map_smul (forward i) _ _)))

private def matrixPairs : Submodule ℚ Mat where
  carrier := {x | Pairs x}
  zero_mem' := pairs_zero
  add_mem' := fun hx hy => pairs_add hx hy
  smul_mem' := fun a _ hx => pairs_smul a hx

/-- Install the original, untransformed wedge test as a submodule. -/
def wedgeSpace (W : Mat → Prop) (hw : ∀ x, W x ↔ Pairs
    (fun i j => change i (fun a => change j (fun b => x a b)))) : Submodule ℚ Mat where
  carrier := {x | W x}
  zero_mem' := (hw _).mpr ((matrixPairs.comap matrixForward).zero_mem)
  add_mem' := fun hx hy => (hw _).mpr ((matrixPairs.comap matrixForward).add_mem
    ((hw _).mp hx) ((hw _).mp hy))
  smul_mem' := fun a _ hx => (hw _).mpr ((matrixPairs.comap matrixForward).smul_mem a
    ((hw _).mp hx))

private noncomputable def liftAt (c : Rows) : Word → (SeqQ →ₗ[ℚ] ℚ)
  | [] => LinearMap.proj []
  | i :: w =>
    { toFun := fun f => c i (fun a => liftAt c w (fun v => f (a :: v)))
      map_add' := fun f g => (congrArg (c i) (funext (fun a => map_add (liftAt c w)
        (fun v => f (a :: v)) (fun v => g (a :: v))))).trans (map_add (c i) _ _)
      map_smul' := fun r f => (congrArg (c i) (funext (fun a => map_smul (liftAt c w)
        r (fun v => f (a :: v))))).trans (map_smul (c i) _ _) }

private noncomputable def liftW (c : Rows) : SeqQ →ₗ[ℚ] SeqQ where
  toFun f w := liftAt c w f
  map_add' f g := funext (fun w => map_add (liftAt c w) f g)
  map_smul' r f := funext (fun w => map_smul (liftAt c w) r f)

private theorem lift_cons (c : Rows) (f : SeqQ) (i : A3.Letter) (w : Word) :
    liftW c f (i :: w) = c i (fun a => liftW c (fun v => f (a :: v)) w) := rfl

private theorem inverseW (c d : Rows) (h : ∀ i x, c i (fun a => d a x) = x i)
    (f : SeqQ) : ∀ w, liftW c (liftW d f) w = f w
  | [] => rfl
  | i :: w =>
    (congrArg (c i) (funext (fun a =>
      (commute d a (liftAt c w) (fun b => liftW d (fun v => f (b :: v)))).symm))).trans
      ((h i (fun b => liftW c (liftW d (fun v => f (b :: v))) w)).trans
        (inverseW c d h (fun v => f (i :: v)) w))

private theorem lift_zero_of (c : Rows) (f : SeqQ) (w : Word)
    (h : ∀ v : Word, v.length = w.length → f v = 0) :
    liftW c f w = 0 :=
  match w with
  | [] => h [] rfl
  | i :: t => (congrArg (c i) (funext (fun a => lift_zero_of c (fun v => f (a :: v)) t
      (fun v hv => h (a :: v) (congrArg Nat.succ hv))))).trans (map_zero _)

private theorem lift_supported (c : Rows) {n : ℕ} {f : SeqQ} (h : supported n f) :
    supported n (liftW c f) :=
  fun w hw => lift_zero_of c f w (fun v hv => h v (hv.symm ▸ hw))

private theorem lift_suffix (c : Rows) (W : Submodule ℚ Mat)
    (x : A3.Letter → A3.Letter → SeqQ) (h : ∀ v, (fun a b => x a b v) ∈ W) :
    ∀ v, (fun a b => liftW c (x a b) v) ∈ W
  | [] => h []
  | i :: v => row_mem c i W
      (fun j a b => liftW c (fun t => x a b (j :: t)) v)
      (fun j => lift_suffix c W (fun a b t => x a b (j :: t)) (fun t => h (j :: t)) v)

private theorem lift_adj (c : Rows) (W V : Submodule ℚ Mat)
    (h : ∀ x ∈ W, trans2 c x ∈ V) (f : SeqQ)
    (hf : ∀ u v : Word, (fun a b => f (u ++ a :: b :: v)) ∈ W) :
    ∀ u v : Word, (fun i j => liftW c f (u ++ i :: j :: v)) ∈ V
  | [], v => h _ (lift_suffix c W (fun a b t => f (a :: b :: t)) (hf []) v)
  | i :: u, v => row_mem c i V
      (fun j a b => liftW c (fun t => f (j :: t)) (u ++ a :: b :: v))
      (fun j => lift_adj c W V h (fun t => f (j :: t)) (fun r t => hf (j :: r) t) u v)

private theorem to_first (f : SeqQ)
    (hf : ∀ i : A3.Letter, 3 ≤ i.val → ∀ v : Word, f (i :: v) = 0) :
    First (liftW forward f) :=
  fun i hi hj hk w =>
    let hz : ∀ j : A3.Letter, 3 ≤ j.val → liftW forward (fun t => f (j :: t)) w = 0 :=
      fun j h => lift_zero_of _ _ _ (fun v _ => hf j h v)
    (lift_cons _ _ _ _).trans (show change i _ = 0 from by
      fin_cases i <;> simp (config := { decide := true }) [change, hz 3 (by decide), hz 4 (by decide), hz 5 (by decide),
        hz 6 (by decide), hz 7 (by decide), hz 8 (by decide)] at hi hj hk ⊢)

private theorem from_first (f : SeqQ) (hf : First f) :
    ∀ i : A3.Letter, 3 ≤ i.val → ∀ v : Word, liftW backward f (i :: v) = 0 :=
  fun i hi w =>
    let hz : ∀ j : A3.Letter, j ≠ 2 → j ≠ 5 → j ≠ 6 →
        liftW backward (fun t => f (j :: t)) w = 0 :=
      fun j h₁ h₂ h₃ => lift_zero_of _ _ _ (fun v _ => hf j h₁ h₂ h₃ v)
    (lift_cons _ _ _ _).trans (show invChange i _ = 0 from by
      fin_cases i <;> simp (config := { decide := true }) [invChange, hz 0 (by decide) (by decide) (by decide),
        hz 1 (by decide) (by decide) (by decide), hz 3 (by decide) (by decide) (by decide),
        hz 4 (by decide) (by decide) (by decide), hz 7 (by decide) (by decide) (by decide),
        hz 8 (by decide) (by decide) (by decide)] at hi ⊢)

/-- The tensorwise alphabet change induces an equivalence of the homogeneous spaces. -/
noncomputable def transport (W : Submodule ℚ Mat) (hw : ∀ x, x ∈ W ↔ Pairs
    (fun i j => change i (fun a => change j (fun b => x a b)))) (n : ℕ) :
    weightSpace (physicalSpace W) n ≃ₗ[ℚ] weightSpace space n where
  toFun f := ⟨liftW forward f.val,
    ⟨lift_adj forward W matrixPairs (fun x hx => (hw x).mp hx) f.val f.property.1.1,
      to_first f.val f.property.1.2⟩, lift_supported forward f.property.2⟩
  invFun f := ⟨liftW backward f.val,
    ⟨lift_adj backward matrixPairs W
      (fun x hx => (hw _).mpr (show trans2 forward (trans2 backward x) ∈ matrixPairs from
        (inverse2 forward backward change_invChange x).symm ▸ hx)) f.val f.property.1.1,
      from_first f.val f.property.1.2⟩, lift_supported backward f.property.2⟩
  left_inv f := Subtype.ext (funext (inverseW backward forward invChange_change f.val))
  right_inv f := Subtype.ext (funext (inverseW forward backward change_invChange f.val))
  map_add' f g := Subtype.ext (map_add (liftW forward) f.val g.val)
  map_smul' r f := Subtype.ext (map_smul (liftW forward) r f.val)

theorem finrank_transport (W : Submodule ℚ Mat) (hw : ∀ x, x ∈ W ↔ Pairs
    (fun i j => change i (fun a => change j (fun b => x a b)))) (n : ℕ) :
    Module.finrank ℚ (weightSpace (physicalSpace W) n) =
      Module.finrank ℚ (weightSpace space n) :=
  (transport W hw n).finrank_eq

end A3
