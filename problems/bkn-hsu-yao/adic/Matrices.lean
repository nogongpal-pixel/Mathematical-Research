/-
Model ID: GPT-6 (exact ID unavailable)
The literal matrix entries of the five highest weight representations.
-/
import Highest
noncomputable section
namespace BKN.Five.Highest
open Matrix Standard Topology
attribute [local instance] Sample.comm Sample.alg
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000

abbrev BasisIndex (i : Fin 5) := Slot (shape i)
abbrev Key := (i : Fin 5) × BasisIndex i × BasisIndex i
abbrev Table (R : Type*) := (i : Fin 5) → Matrix (BasisIndex i) (BasisIndex i) R
variable {R : Type*}

def read (T : Table R) (j : Key) : R := T j.1 j.2.1 j.2.2
def table (a : Key → R) : Table R := fun i => Matrix.of fun u v => a ⟨i,u,v⟩

def slot2 (i j : Fin 2) : Fin 3 := ⟨i.val+j.val,by omega⟩

def key : Label → Key
  | .inl _ => ⟨0,(0,0),(0,0)⟩
  | .inr (.inl i) => ⟨1,(i.1,0),(i.2,0)⟩
  | .inr (.inr (.inl i)) => ⟨2,(0,i.1),(0,i.2)⟩
  | .inr (.inr (.inr (.inl (i,j)))) => ⟨3,(i.1,j.1),(i.2,j.2)⟩
  | .inr (.inr (.inr (.inr (i,j,k)))) =>
    ⟨4,(slot2 i.1 j.1,k.1),(slot2 i.2 j.2,k.2)⟩

def factor : Label → ℕ
  | .inr (.inr (.inr (.inr (i,j,_)))) => if i.2 = j.2 then 2 else 1
  | _ => 1

lemma slot2_surj : ∀ i : Fin 3, ∃ j k : Fin 2, slot2 j k = i := by decide

theorem key_surj : Function.Surjective key := by
  rintro ⟨k,⟨a,b⟩,c,d⟩
  fin_cases k
  all_goals simp only [shape,Axis,deg] at a b c d
  · fin_cases a; fin_cases b; fin_cases c; fin_cases d; exact ⟨.inl (),rfl⟩
  · fin_cases b; fin_cases d; exact ⟨.inr (.inl (a,c)),rfl⟩
  · fin_cases a; fin_cases c; exact ⟨.inr (.inr (.inl (b,d))),rfl⟩
  · exact ⟨.inr (.inr (.inr (.inl ((a,c),(b,d))))),rfl⟩
  obtain ⟨i,j,rfl⟩ := slot2_surj a
  obtain ⟨u,v,rfl⟩ := slot2_surj c
  exact ⟨.inr (.inr (.inr (.inr ((i,u),(j,v),(b,d))))),rfl⟩

variable [CommRing R]

def point (p : Point R) : ProductGroup R :=
  (p.z,
   ⟨Matrix.of fun i j => p.x (i,j), (Matrix.det_fin_two _).trans p.dx⟩,
   ⟨Matrix.of fun i j => p.y (i,j), (Matrix.det_fin_two _).trans p.dy⟩)

def omega : ProductGroup R →* Table R where
  toFun g i := rep (shape i) g
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

lemma point_group (g : G) : point (ofG g) = g := rfl

lemma square_coeff (A : Two R) (i j k l : Fin 2) :
    A i j * A k l + A i l * A k j =
      (if j = l then (2:R) else 1) * square A (slot2 i k) (slot2 j l) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l
  all_goals simp [square,slot2] <;> ring

theorem block_key (p : Point R) (i : Label) :
    block p i = (factor i:R) * read (omega (point p)) (key i) := by
  rcases i with _|i|j|⟨i,j⟩|⟨i,j,k⟩
  all_goals simp only [block, Sum.elim_inl, Sum.elim_inr, factor, key, read, omega,
    MonoidHom.coe_mk, OneHom.coe_mk, rep, entries, Matrix.of_apply, shape, power]
  all_goals simp [point]
  have e := square_coeff (Matrix.of fun a b => p.x (a,b)) i.1 i.2 j.1 j.2
  simp only [Matrix.of_apply,Prod.mk.eta] at e
  rw [e]
  split <;> ring

lemma factor_ne (i : Label) : (factor i : F) ≠ 0 := by
  rcases i with _|i|j|⟨i,j⟩|⟨i,j,k⟩
  all_goals norm_num [factor]
  split <;> norm_num

def chooseLabel (j : Key) : Label := (key_surj j).choose

def entry (j : Key) : imageAlgebra :=
  algebraMap F imageAlgebra (factor (chooseLabel j):F)⁻¹ * generator (chooseLabel j)

lemma entry_at {S : Type*} [CommRing S] [Algebra F S]
    (s : Point S) (φ : imageAlgebra →ₐ[F] S)
    (h : ∀ l, φ (generator l) = block s l) (j : Key) :
    φ (entry j) = read (omega (point s)) j := by
  rw [entry,map_mul, AlgHom.commutes,h,block_key,← mul_assoc]
  have hc : key (chooseLabel j) = j := (key_surj j).choose_spec
  rw [hc, ← map_natCast (algebraMap F S), ← map_mul,inv_mul_cancel₀ (factor_ne _),map_one,one_mul]

theorem entry_embed (g : G) (j : Key) :
    embed g (entry j) = read (omega g) j :=
  entry_at (ofG g) (embed g) (congrFun (coordinates g)) j

theorem entry_sample (s : Sample) (j : Key) :
    (entry j).val s = read (omega (point s.p)) j :=
  entry_at s.p ((eval s).comp imageAlgebra.val) (sample_coord s) j

lemma generator_entry (l : Label) :
    generator l = (factor l:imageAlgebra) * entry (key l) := by
  apply Subtype.ext
  funext s
  change eval s (block universal l) = _
  rw [sample_coord,block_key]
  change _ = ((eval s).comp imageAlgebra.val) ((factor l:imageAlgebra) * entry (key l))
  rw [map_mul,map_natCast,entry_at s.p _ (sample_coord s)]

abbrev RingKey := MvPolynomial Key F
def expand : Polys →ₐ[F] RingKey :=
  MvPolynomial.aeval fun l => (factor l:RingKey) * MvPolynomial.X (key l)

def present : RingKey →ₐ[F] imageAlgebra := MvPolynomial.aeval entry

theorem present_surjective : Function.Surjective present := by
  have h : present.comp expand = presentation := by
    ext i
    simp [expand,present,presentation,generator_entry]
  intro a
  obtain ⟨f,rfl⟩ := presentation_surj a
  exact ⟨expand f,DFunLike.congr_fun h f⟩

lemma eval_present {S : Type*} [CommRing S] [Algebra F S]
    (p : imageAlgebra →ₐ[F] S) (f : RingKey) :
    p (present f) = MvPolynomial.aeval (fun j => p (entry j)) f :=
  DFunLike.congr_fun (MvPolynomial.comp_aeval entry p) f

lemma on_sample (s : Sample) (f : RingKey) :
    (present f).val s = MvPolynomial.aeval (read (omega (point s.p))) f :=
  (eval_present ((eval s).comp imageAlgebra.val) f).trans
    (congrArg (fun a : Key → s.R => MvPolynomial.aeval a f) (funext (entry_sample s)))

lemma on_group (g : G) (f : RingKey) :
    embed g (present f) = MvPolynomial.aeval (read (omega g)) f :=
  (eval_present (embed g) f).trans
    (congrArg (fun a : Key → F => MvPolynomial.aeval a f) (funext (entry_embed g)))

theorem ker_points (f : RingKey) : present f = 0 ↔
    ∀ s : Sample, MvPolynomial.aeval (read (omega (point s.p))) f = 0 :=
  ⟨fun h s => (on_sample s f).symm.trans (congrArg (fun v : imageAlgebra => v.val s) h),
    fun h => Subtype.ext (funext fun s => (on_sample s f).trans (h s))⟩

theorem ker_group (f : RingKey) : present f = 0 ↔
    ∀ g : G, MvPolynomial.aeval (read (omega g)) f = 0 :=
  ⟨fun h g => (on_group g f).symm.trans ((congrArg (embed g) h).trans (map_zero _)),
    fun h => Subtype.ext (dense_zero (image_le (present f).property)
      (funext fun g => (on_group g f).trans (h g)))⟩

/-- The polynomial closure of the literal matrices of the representations. -/
def ZeroSet (x : Table F) : Prop :=
  ∀ f : RingKey, (∀ g : G, MvPolynomial.aeval (read (omega g)) f = 0) →
    MvPolynomial.aeval (read x) f = 0

def atPoint (p : X) : Table F := table fun j => p (entry j)
def locusPoint (p : X) : {x // ZeroSet x} :=
  ⟨atPoint p,fun f h => (eval_present p f).symm.trans
    ((congrArg p ((ker_group f).mpr h)).trans (map_zero p))⟩

abbrev ClosedPoints := {x // ZeroSet x}

def obtainPoint (x : ClosedPoints) : X :=
  let eqv := Ideal.quotientKerAlgEquivOfSurjective present_surjective
  let L := Ideal.Quotient.liftₐ (RingHom.ker present) (MvPolynomial.aeval (read x.val))
    (fun f h => x.property f ((ker_group f).mp h))
  L.comp eqv.symm.toAlgHom

lemma obtain_present (x : ClosedPoints) (f : RingKey) :
    obtainPoint x (present f) = MvPolynomial.aeval (read x.val) f := by
  let eqv := Ideal.quotientKerAlgEquivOfSurjective present_surjective
  let L := Ideal.Quotient.liftₐ (RingHom.ker present) (MvPolynomial.aeval (read x.val))
    (fun f h => x.property f ((ker_group f).mp h))
  change L (eqv.symm (eqv (Ideal.Quotient.mk _ f))) = _
  rw [eqv.symm_apply_apply]
  rfl

lemma obtain_entry (x : ClosedPoints) (j : Key) : obtainPoint x (entry j) = read x.val j :=
  (congrArg (obtainPoint x) (MvPolynomial.aeval_X entry j).symm).trans
    ((obtain_present x (MvPolynomial.X j)).trans (MvPolynomial.aeval_X (read x.val) j))

lemma obtain_inverse (p : X) : obtainPoint (locusPoint p) = p := by
  ext a
  obtain ⟨f,rfl⟩ := present_surjective a
  exact (obtain_present _ _).trans (eval_present p f).symm

lemma locus_inverse (x : ClosedPoints) : locusPoint (obtainPoint x) = x :=
  Subtype.ext (funext fun i => Matrix.ext fun j k => obtain_entry x ⟨i,j,k⟩)

lemma continuous_read (j : Key) : Continuous (fun T : Table F => read T j) :=
  (continuous_apply j.1).matrix_elem _ _

lemma to_matrix : Continuous atPoint :=
  continuous_pi fun i => continuous_matrix fun j k =>
    evaluation_continuous (entry ⟨i,j,k⟩)

lemma from_matrix : Continuous obtainPoint := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro i
  change Continuous (fun x : ClosedPoints => obtainPoint x (generator i))
  simp only [generator_entry, map_mul, map_natCast, obtain_entry]
  exact continuous_const.mul ((continuous_read _).comp continuous_subtype_val)

def matrixHomeo : X ≃ₜ ClosedPoints where
  toFun := locusPoint
  invFun := obtainPoint
  left_inv := obtain_inverse
  right_inv := locus_inverse
  continuous_toFun := to_matrix.subtype_mk _
  continuous_invFun := from_matrix

def actualHomeo : AlgebraPoint ≃ₜ ClosedPoints :=
  comparison.trans matrixHomeo

def matrixPoint (g : G) : ClosedPoints := ⟨omega g,fun _ h => h g⟩

theorem matrix_eval (g : G) : actualHomeo (algebraMapPoint g) = matrixPoint g :=
  Subtype.ext (funext fun i => Matrix.ext fun j k => entry_embed g ⟨i,j,k⟩)

lemma matrix_embedding : IsOpenEmbedding matrixPoint :=
  (show actualHomeo ∘ algebraMapPoint = matrixPoint from funext matrix_eval) ▸
    actualHomeo.isOpenEmbedding.comp openEmbedding_group

def scalar (T : Table R) : R := read T (key (.inl ()))

lemma scalar_actual (p : AlgebraPoint) :
    scalar (actualHomeo p).val = p normalZ := by
  have h := generator_entry (.inl ())
  simp [factor] at h
  change (ofAlgebra p) (entry (key (.inl ()))) = _
  rw [← h]
  rfl

theorem matrix_range : Set.range matrixPoint = {x : ClosedPoints | scalar x.val ≠ 0} := by
  ext x
  obtain ⟨p,rfl⟩ := actualHomeo.surjective x
  rw [← show actualHomeo ∘ algebraMapPoint = matrixPoint from funext matrix_eval,
    Set.range_comp, range_group]
  simp only [Set.mem_setOf_eq,scalar_actual]
  exact ⟨fun ⟨q,hq,h⟩ => (actualHomeo.injective h) ▸ hq, fun h => ⟨p,h,rfl⟩⟩

lemma eval_continuous (f : RingKey) :
    Continuous (fun T : Table F => MvPolynomial.aeval (read T) f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.aeval_C] using
      (continuous_const : Continuous fun _ : Table F => algebraMap F F a)
  | add _ _ e h => simpa only [map_add] using e.add h
  | mul_X _ i e => simpa only [map_mul,MvPolynomial.aeval_X] using e.mul (continuous_read i)


lemma closed_zero : IsClosed {x : Table F | ZeroSet x} := by
  simp only [ZeroSet,Set.setOf_forall]
  exact isClosed_iInter fun f => isClosed_iInter fun _ =>
    isClosed_eq (eval_continuous f) continuous_const

theorem key_card : Fintype.card Key = 61 := by
  simp only [Key,Fintype.card_sigma,Fintype.card_prod,BasisIndex,Slot,Axis,Fintype.card_fin]
  decide

end BKN.Five.Highest
#print axioms BKN.Five.Highest.block_key
#print axioms BKN.Five.Highest.key_card
#print axioms BKN.Five.Highest.present_surjective
#print axioms BKN.Five.Highest.ker_points
#print axioms BKN.Five.Highest.ker_group
#print axioms BKN.Five.Highest.matrix_eval
#print axioms BKN.Five.Highest.matrix_range
#print axioms BKN.Five.Highest.closed_zero
