import MST87.Gaps

/-!
The overpartitions in the source paper are represented by decreasing lists of
positive parts with a Boolean overline flag. The local test scans the list from
right to left, starting with a virtual successor of size zero.
-/
namespace MST87.Gaps
noncomputable section
open Finset

def Original (n : ℕ) (xs : List Part) : Prop :=
  weight xs = n ∧ (∀ x ∈ xs, 0<x.1) ∧ Valid 0 xs.reverse

def skip : List Part → List Part := List.filter (fun x => decide (0<x.1))

def unpack (xs : List Part) := (skip xs).reverse

def pack (n : ℕ) (xs : List Part) :=
  List.replicate (n-xs.length) ((0,false) : Part) ++ xs.reverse

lemma weight_append (xs ys : List Part) : weight (xs++ys)=weight xs + weight ys := by
  induction xs with
  | nil => simp [weight]
  | cons x xs ih => simp [weight,ih,add_assoc]

lemma weight_reverse (xs : List Part) : weight xs.reverse = weight xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [weight_append,weight,ih,add_comm]

lemma weight_skip (xs : List Part) : weight (skip xs) = weight xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : 0<x.1
    · simp [skip,h,weight,←ih]
    · simp [skip,weight,show x.1=0 by omega] at ih ⊢
      exact ih

lemma skip_pos (xs : List Part) : ∀ x ∈ skip xs, 0 < x.1 := by
  intro x hx
  exact of_decide_eq_true (List.mem_filter.mp hx).2


lemma valid_pos {xs : List Part} {p : ℕ} (h : Valid p xs) (hp : 0<p) :
    ∀ x ∈ xs, 0<x.1 := by
  induction xs generalizing p with
  | nil => simp
  | cons x xs ih =>
    have hx := hp.trans_le h.1.1
    exact List.forall_mem_cons.mpr ⟨hx,ih h.2 hx⟩

lemma skip_of_pos {xs : List Part} (h : ∀ x∈xs, 0<x.1) : skip xs=xs := by
  exact List.filter_eq_self.mpr fun x hx => decide_eq_true (h x hx)

lemma valid_skip {xs : List Part} (h : Valid 0 xs) :
    Valid 0 (skip xs) ∧
      List.replicate (xs.length-(skip xs).length) ((0,false) : Part) ++ skip xs = xs := by
  induction xs with
  | nil => simp [skip,Valid]
  | cons x xs ih =>
    by_cases hx : 0<x.1
    · have hs : skip (x::xs)=x::xs :=
        skip_of_pos (List.forall_mem_cons.mpr ⟨hx,valid_pos h.2 hx⟩)
      simp [hs,h]
    · have he : x=(0,false) := by
        have hi := h.1.2.1
        exact Prod.ext (by simp; omega) (by cases hh : x.2 <;> simp; have := hi hh; omega)
      subst x
      obtain ⟨ha,hb⟩ := ih h.2
      have hl : (skip xs).length ≤ xs.length := List.length_filter_le _ _
      have hf : skip ((0,false)::xs) = skip xs := by simp [skip]
      rw [hf,List.length_cons,show xs.length+1-(skip xs).length=xs.length-(skip xs).length+1 by omega,
        List.replicate_succ,List.cons_append,hb]
      exact ⟨ha,rfl⟩

lemma unpack_ok {n : ℕ} {xs : List Part} (h : Restricted n xs) :
    Original n (unpack xs) ∧ pack n (unpack xs) = xs := by
  obtain ⟨ha,hb⟩ := valid_skip h.2.2
  simp only [Original,unpack,weight_reverse,weight_skip,h.2.1,List.mem_reverse,
    List.reverse_reverse,pack,List.length_reverse,←h.1]
  exact ⟨⟨trivial,skip_pos xs,ha⟩,hb⟩

lemma length_le {xs : List Part} (h : ∀ x∈xs,0<x.1) :
    xs.length ≤ weight xs := by
  induction xs with
  | nil => simp [weight]
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := List.forall_mem_cons.mp h
    rw [List.length_cons,weight]
    have := ih hxs
    omega

lemma pad (k : ℕ) {xs : List Part} (hv : Valid 0 xs) (hp : ∀ x∈xs,0<x.1) :
    let ys := List.replicate k ((0,false):Part) ++ xs
    weight ys = weight xs ∧ Valid 0 ys ∧ skip ys = xs := by
  induction k with
  | zero => simpa using And.intro hv (skip_of_pos hp)
  | succ k ih =>
    simp only [List.replicate_succ,List.cons_append,weight,Valid]
    simp [Allowed,skip] at ih ⊢
    exact ih

lemma pack_ok {n : ℕ} {xs : List Part} (h : Original n xs) :
    Restricted n (pack n xs) ∧ unpack (pack n xs) = xs := by
  have he := length_le h.2.1
  obtain ⟨ha,hb,hc⟩ := pad (n-xs.length) h.2.2 (by simpa using h.2.1)
  rw [weight_reverse,h.1] at ha
  refine ⟨⟨?_,ha,hb⟩,?_⟩
  · simp only [pack,List.length_append,List.length_replicate,List.length_reverse]
    exact Nat.sub_add_cancel (h.1 ▸ he)
  · rw [unpack,pack,hc,List.reverse_reverse]

lemma original_set (n : ℕ) :
    {xs : List Part | Original n xs} = unpack '' {xs : List Part | Restricted n xs} := by
  ext xs
  exact ⟨fun h => ⟨pack n xs,(pack_ok h).1,(pack_ok h).2⟩,
    fun ⟨ys,hys,e⟩ => e ▸ (unpack_ok hys).1⟩

theorem original_finite (n : ℕ) : {xs : List Part | Original n xs}.Finite := by
  rw [original_set]
  exact (restricted_finite n).image unpack

theorem original_count (n : ℕ) :
    ({xs : List Part | Original n xs}.ncard : ℤ) = t n := by
  rw [←restricted_count n]
  apply congrArg
  exact Set.ncard_congr (fun xs _ => pack n xs) (fun _ h => (pack_ok h).1)
    (fun _ _ h g e => (pack_ok h).2.symm.trans ((congrArg unpack e).trans (pack_ok g).2))
    (fun ys h => ⟨unpack ys,(unpack_ok h).1,(unpack_ok h).2⟩)

end
end MST87.Gaps
