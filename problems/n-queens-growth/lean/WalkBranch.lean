import WalkDefs

/-! Mass identities for one branching node. The product of child
masses divides exactly in every active branch. Restricting to a
longer prefix multiplies the child prefix mass by the same scale. -/
namespace QueensWalk
open QueensChain

variable {α : Type} {r : Rule α} {C : α → Law α} {e : α} {p : List α}

theorem branch_mem :
    p ∈ (branch r C).paths ↔ ∃ e ∈ r.moves [], ∃ q ∈ (C e).paths, e :: q = p := by
  simp only [branch,List.mem_flatMap,List.mem_map]

theorem branch_nd (nd : ∀ e ∈ r.moves [], (C e).paths.Nodup) :
    (branch r C).paths.Nodup := by
  refine List.pairwise_flatMap.mpr ⟨fun e he =>
    List.pairwise_map.mpr ((nd e he).imp fun {_ _} h eq => h (List.cons.inj eq).2),
    (r.nd []).imp ?_⟩
  intro e f ne x hx y hy eq
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
  exact ne (List.cons.inj eq).1

theorem factor_exact (C : α → Law α) (he : e ∈ r.moves []) :
    (C e).mass * factor r C e = r.score [] e * common r C := by
  have dvd : (C e).mass ∣ common r C :=
    QueensGrowth.divides_prod (List.mem_map.mpr ⟨e,he,rfl⟩)
  rw [factor, ← Nat.mul_assoc, Nat.mul_div_cancel' dvd, Nat.mul_comm]

theorem common_pos (pos : ∀ e ∈ r.moves [], 0 < (C e).mass) : 0 < common r C :=
  mult_pos pos

theorem factor_pos (pos : ∀ e ∈ r.moves [], 0 < (C e).mass)
    (he : e ∈ r.moves []) : 0 < factor r C e := by
  apply Nat.pos_of_mul_pos_left (a := (C e).mass)
  rw [factor_exact C he]
  exact Nat.mul_pos (r.positive [] e he) (common_pos pos)

theorem sum_branches (r : Rule α) (C : α → Law α) (g : List α → Nat) :
    total (branch r C).paths g =
      total (r.moves []) (fun e => total (C e).paths (fun p => g (e :: p))) := by
  rw [branch,QueensPadding.total_flatMap]
  simp only [total,List.map_map,Function.comp_def]

theorem branch_mass (r : Rule α) (C : α → Law α) :
    total (branch r C).paths (branch r C).weight =
    total (r.moves []) (r.score []) * common r C := by
  rw [sum_branches, ← total_mul]
  refine congrArg List.sum (List.map_congr_left ?_)
  intro e he
  change total (C e).paths (fun p => (C e).weight p * factor r C e) = _
  rw [total_mul]
  exact factor_exact C he

theorem branch_prefix [DecidableEq α] (C : α → Law α) (he : e ∈ r.moves [])
    (i : Nat) (p : List α) :
    prefixMass (branch r C).paths (branch r C).weight (i+1) (e::p) =
    prefixMass (C e).paths (C e).weight i p * factor r C e := by
  rw [prefixMass,sum_branches]
  let T := prefixMass (C e).paths (C e).weight i p * factor r C e
  calc
    _ = total (r.moves []) (fun a => indicator a e * T) := by
      refine congrArg List.sum (List.map_congr_left ?_)
      intro a _
      by_cases h : a = e
      · subst a
        rw [indicator, if_pos rfl, Nat.one_mul]
        unfold T prefixMass
        rw [← total_mul]
        refine congrArg List.sum (List.map_congr_left ?_)
        intro q _
        simp only [List.take_succ_cons,List.cons.injEq,true_and]
        by_cases hp : q.take i = p.take i <;> simp [hp,branch]
      · simp [List.take_succ_cons,h,indicator,total_const]
    _ = _ := by rw [total_mul, unique_hit (r.nd []) he,Nat.one_mul]

theorem branch_head [DecidableEq α] (C : α → Law α) (he : e ∈ r.moves [])
    (p : List α) :
    total (r.moves []) (r.score []) *
        prefixMass (branch r C).paths (branch r C).weight 1 (e::p) =
    r.score [] e * prefixMass (branch r C).paths (branch r C).weight 0 (e::p) := by
  rw [branch_prefix C he 0, prefix_start,prefix_start,branch_mass]
  rw [← Law.mass, factor_exact C he]
  ac_rfl

end QueensWalk
