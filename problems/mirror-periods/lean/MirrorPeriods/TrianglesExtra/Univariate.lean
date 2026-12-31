module

public import MirrorPeriods.TrianglesExtra.Four
public import MirrorPeriods.Triangles.Rigidity

/-!
# Univariate coefficients on rows and columns of a Laurent polynomial
-/

@[expose] public section
noncomputable section
open Finset Polynomial
namespace MirrorPeriods.Triangles.ZM

variable {n m u v : V} {f g h : LP} {a b k l x y : ℕ} {L R : Multiset ℕ} {c p : ℤ}
variable {i j d : ℤ} {r w : ℕ}
def point (n u : V) (k : ℕ) := u + (k:ℤ) • tan n

theorem point_inj (hn : Prim n) (u : V) : Function.Injective (point n u) := by
  intro k l he
  have h := smul_inj hn.tangent.ne (add_left_cancel he)
  omega

def along (hn : Prim n) (u : V) (f : LP) : ℂ[X] :=
  Polynomial.ofFinsupp ⟨Finsupp.comapDomain (point n u) f.coeff (point_inj hn u).injOn⟩

@[simp] theorem along_coeff (hn : Prim n) (u : V) (f : LP) (k : ℕ) :
    (along hn u f).coeff k = f.coeff (point n u k) := by
  exact Finsupp.comapDomain_apply _ _ _ _

@[simp] theorem point_zero (n u : V) : point n u 0 = u := by
  rw [point,Nat.cast_zero,zero_smul,add_zero]

theorem point_prev (n u : V) (k : ℕ) : -tan n + point n u (k+1) = point n u k := by
  rw [point,point,Nat.cast_succ,add_smul,one_smul,← add_assoc,add_comm _ (tan n)]
  rw [add_assoc,add_left_comm (-tan n),neg_add_cancel_left]

theorem low_zero_coeff (h : low n i f) (hu : height n u < i) : f.coeff u = 0 := by
  by_contra hh
  exact not_lt.mpr (h.le (Finsupp.mem_support_iff.mpr hh)) hu

theorem low_div (hf : f ≠ 0) (hh : low n i (f*g)) : low n (i-H n f) g := by
  by_cases hg : g = 0
  · rw [hg]; exact low_zero _ _
  rw [← le_H hg]
  have he := (le_H (mul_ne_zero hf hg)).mpr hh
  rw [H_mul n hf hg] at he
  omega

theorem along_bin (hn : Prim n) (hu : height m u = 0) (hd : det m n = 1)
    (hf : low m 0 f) : along hn u (bin n*f) = (X+1) * along hn u f := by
  ext k
  rw [bin,add_mul,one_mul,along_coeff,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,mon_coeff_mul,
    add_mul,one_mul,Polynomial.coeff_add,along_coeff]
  cases k
  · rw [coeff_X_mul_zero,point_zero,low_zero_coeff hf (show height m (-tan n + u) < 0 by
        rw [height_add,height_neg,height_tan,hu,hd]; decide)]
    simp
  rw [coeff_X_mul,along_coeff,point_prev,add_comm]

theorem low_div_bin (hd : det m n = 1) (hh : low m 0 (bin n*f)) : low m 0 f := by
  simpa only [H_bin,hd,min_eq_left (by decide : (0:ℤ) ≤ 1),sub_zero] using low_div (bin_ne n) hh

theorem along_pow (hn : Prim n) (hu : height m u = 0) (hd : det m n = 1)
    (k : ℕ) (hf : low m 0 (bin n^k*f)) :
    along hn u (bin n^k*f) = (X+1)^k * along hn u f := by
  induction k
  · simp
  case succ k ih =>
    rw [pow_succ',mul_assoc] at hf
    have hh := low_div_bin hd hf
    rw [pow_succ',mul_assoc,along_bin hn hu hd hh,ih hh,pow_succ',mul_assoc]

theorem along_vanish (hn : Prim n) (hu : height m u = 0) (hd : det m n = 1)
    (hf : low m 0 f) (hv : Vanish n k f) : (X+1)^k ∣ along hn u f := by
  obtain ⟨g,hg⟩ := hv
  rw [Int.toNat_natCast] at hg
  rw [hg] at hf ⊢
  exact ⟨_,along_pow hn hu hd k hf⟩

def horizontal (f : LP) (k : ℕ) := along prim_ey (tip k) f

def vertical (f : LP) (k : ℕ) := along prim_ex.neg (base k) f

@[simp] theorem horizontal_coeff (f : LP) (k l : ℕ) :
    (horizontal f k).coeff l = f.coeff (l,k) := by
  rw [horizontal,along_coeff]
  congr 1
  ext <;> simp [point,tip,ey,tan]

@[simp] theorem vertical_coeff (f : LP) (k l : ℕ) :
    (vertical f k).coeff l = f.coeff (k,l) := by
  rw [vertical,along_coeff]
  congr 1
  ext <;> simp [point,base,ex,tan]

theorem horizontal_cut (f : LP) (k : ℕ) : horizontal (cut ey k f) k = horizontal f k := by
  ext l
  rw [horizontal_coeff,horizontal_coeff,cut_coeff,ey_height,ite_eq_left rfl]

theorem vertical_cut (f : LP) (k : ℕ) : vertical (cut ex k f) k = vertical f k := by
  ext l
  rw [vertical_coeff,vertical_coeff,cut_coeff,ex_height,ite_eq_left rfl]

theorem horizontal_dvd (hf : low ex 0 f) (hv : Vanish ey k f) (l : ℕ) :
    (X+1)^k ∣ horizontal f l := by
  exact along_vanish prim_ey (by rw [ex_height]; rfl) (by decide) hf hv

theorem vertical_dvd (hf : low ey 0 f) (hv : Vanish ex k f) (l : ℕ) :
    (X+1)^k ∣ vertical f l := by
  exact along_vanish prim_ex.neg (by rw [ey_height]; rfl) (by decide) hf (vanish_neg.mpr hv)

theorem Triangle.layers {P : Nat.Partition a} {Q : Nat.Partition b}
    (s : Sides a b) (t : Triangle a b f) (hf : StrictPath f)
    (hl : parts ex f = P.parts) (hr : parts ey f = Q.parts) :
    Layers P Q (horizontal f) (vertical f) := by
  have hx : low ex 0 f := (le_H hf.ne).mp (t.Hx s).ge
  have hy : low ey 0 f := (le_H hf.ne).mp (t.Hy s).ge
  constructor
  · intro i j; rw [vertical_coeff,horizontal_coeff]
  · rw [horizontal_coeff]; exact Finsupp.mem_support_iff.mp t.zero
  · intro i j hij
    rw [horizontal_coeff] at hij
    have he := (t.inside _ (Finsupp.mem_support_iff.mpr hij)).2.2
    change (a:ℤ)*j + b*i ≤ (a:ℤ)*b at he
    have he' : a*j+b*i ≤ a*b := by exact_mod_cast he
    simpa only [mul_comm i b,mul_comm j a,add_comm (b*i)] using he'
  · intro i
    have hh := ((hf.profile prim_ey).conditions prim_ey) i
    rw [t.Hy s,zero_add,hr] at hh
    exact horizontal_cut f i ▸ horizontal_dvd (hx.cut _ _) hh i
  intro j
  have hh := ((hf.profile prim_ex).conditions prim_ex) j
  rw [t.Hx s,zero_add,hl] at hh
  exact vertical_cut f j ▸ vertical_dvd (hy.cut _ _) hh j

theorem Realized.layers {P : Nat.Partition a} {Q : Nat.Partition b}
    (s : Sides a b) (h : Realized a b P.parts Q.parts) :
    ∃ U V : ℕ → ℂ[X], Layers P Q U V := by
  obtain ⟨f,t,hf,hl,hr⟩ := h
  exact ⟨_,_,t.layers s (t.path s hf) hl hr⟩

theorem strict_bad (k : ℕ) (hk : 0 < k) : Z 4 (4*k+5) < count 4 (4*k+5) := by
  classical
  obtain ⟨hc,z,hz⟩ := nonrealizable ℂ hk
  have s : Sides 4 (4*k+5) := ⟨by decide,by omega,hc⟩
  rw [card_Z s (by omega),Nat.card_eq_fintype_card,count]
  apply Fintype.card_lt_of_injective_not_surjective (fun x : Actual 4 (4*k+5) => x.val) Subtype.val_injective
  intro h
  obtain ⟨v,rfl⟩ := h z
  obtain ⟨U,V,hL⟩ := Realized.layers s v.property
  exact hz U V hL

end MirrorPeriods.Triangles.ZM
