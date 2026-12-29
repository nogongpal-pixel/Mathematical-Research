import AzumaFibres
import WalkTransition

/-! Compute the compensated mean of a one-step change from the
available moves and their raw scores. A path with no next edge
has zero increment. -/
namespace QueensWalk
open QueensAzuma QueensChain
variable {α : Type} [DecidableEq α] {K i : Nat} {r : Rule α} {p : List α}

def changeAt (g : List α → Int) (i : Nat) (x : List α) :=
  g (x.take (i+1)) - g (x.take i)

def moveChange (g : List α → Int) (p : List α) (e : α) := g (p ++ [e]) - g p

def moveSum (r : Rule α) (g : List α → Int) (p : List α) :=
  isum (r.moves p) fun e => (r.score p e : Int) * moveChange g p e

private theorem one_symbol (S : List α) (nd : S.Nodup) {e : α} (he : e ∈ S)
    (w : Nat) (f : α → Int) :
    isum S (fun a => ((if e = a then w else 0 : Nat):Int) * f a) = (w:Int)*f e := by
  calc
    _ = isum S (fun a => (indicator a e:Int) * ((w:Int)*f e)) := by
      apply isum_congr
      intro a _
      by_cases eq : e = a
      · subst a
        simp [indicator]
      simp [eq,indicator,Ne.symm eq]
    _ = _ := by rw [isum_mul,isum_cast,unique_hit nd he]; simp

private theorem numerator_moves (g : List α → Int) (p : List α) (i : Nat) (r : Rule α) (K : Nat) :
    let L := run K r
    numerator L.paths L.weight i (changeAt g i) p =
      isum (r.moves (p.take i)) (fun e => (transitionMass L i p e : Int) * moveChange g (p.take i) e) := by
  let L := run K r
  let S := r.moves (p.take i)
  let f := moveChange g (p.take i)
  let u := fun (e : α) (x : List α) =>
    if x.take i = p.take i ∧ x[i]? = some e then L.weight x else 0
  have split (x : List α) (hx : x ∈ L.paths) :
      (kernel L.weight i p x : Int) * changeAt g i x = isum S (fun e => (u e x:Int)*f e) := by
    have zero : isum S (fun _ => 0) = 0 := by
      have z := isum_cast S (fun _ => 0)
      simpa [total_const] using z
    by_cases eq : x.take i = p.take i
    · cases symbol : x[i]? with
      | none => simp [u,kernel,changeAt, List.take_succ,symbol,eq,zero]
      | some e =>
        have he : e ∈ S := by unfold S; rw [← eq]; exact (run_spec K r).step x hx i e symbol
        simpa [u,kernel,changeAt,List.take_succ,symbol,eq,f,moveChange] using
          (one_symbol S (r.nd (p.take i)) he (L.weight x) f).symm
    simp [u,kernel,eq,zero]
  have byLetter (e : α) :
      isum L.paths (fun x => (u e x:Int)*f e) = (transitionMass L i p e:Int) * f e := by
    rw [isum_mul,isum_cast]
    rfl
  exact (isum_congr split).trans ((isum_swap L.paths S (fun x e => (u e x:Int) * f e)).trans
    (isum_congr (fun e _ => byLetter e)))

theorem prediction_rule (hp : p ∈ (run K r).paths) (hi : i < K) (g : List α → Int) :
    let L := run K r
    let D := denominator L.paths L.weight K
    let Z := total (r.moves (p.take i)) (r.score (p.take i))
    prediction L.paths L.weight i D (changeAt g i) p * (Z:Int) =
      (D:Int) * moveSum r g (p.take i) := by
  let L := run K r
  let D := denominator L.paths L.weight K
  let Z := total (r.moves (p.take i)) (r.score (p.take i))
  let M := prefixMass L.paths L.weight i p
  let A := numerator L.paths L.weight i (changeAt g i) p
  have num : A * (Z:Int) = moveSum r g (p.take i) * (M:Int) := by
    unfold A moveSum
    rw [numerator_moves,← isum_mul, ← isum_mul]
    apply isum_congr
    intro e he
    have eq : Z * transitionMass L i p e = r.score (p.take i) e * M := by
      have h := transition_rule hp hi e
      rw [if_pos he] at h
      exact h
    calc
      _ = ((Z * transitionMass L i p e : Nat):Int) * moveChange g (p.take i) e := by
        rw [Int.ofNat_mul]; ac_rfl
      _ = _ := by rw [eq,Int.ofNat_mul]; ac_rfl
  change A * ((D/M:Nat):Int) * (Z:Int) = (D:Int) * moveSum r g (p.take i)
  rw [Int.mul_right_comm,num,Int.mul_assoc,← Int.ofNat_mul,
    Nat.mul_div_cancel' (show M ∣ D from prefix_dvd _ hi hp), Int.mul_comm]

#print axioms prediction_rule
end QueensWalk
