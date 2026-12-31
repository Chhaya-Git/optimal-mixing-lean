module
public import Plant130
public import Condition130

@[expose] public section

/-! A planted system count as a sum over decorations and specified
collections of disjoint pairs. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1600000

theorem decorate130 {K : Type} [Fintype K] {d n : ℕ}
    (h : Even (n*d)) (q : ℕ) (ε : ℝ) (ρ : Equiv.Perm K) :
    (∑ σ, plantedLaw126 d q ε n σ * (systems128 ρ d n σ : ℝ)) =
    (∑ f ∈ singleSet115 (Fin n) d q (balancedOne118 d q ε),
      ∑ x : {x : system128 K (Fin n) d // good128 x},
        ((conditioned130 (deal125 h) Prod.swap (ports115 f)
          (endpoints128 x.property ρ)).card:ℝ)) /
    (Fintype.card (space125 d n) * moment118 (deal125 h) q ε 1 : ℝ) := by
  rw [plant130 h ε]
  refine congrArg (fun z : ℝ => z / _) (sum_congr rfl fun f _ => ?_)
  let E (σ : space125 d n) (x : {x : system128 K (Fin n) d // good128 x}) :=
    opp115 (deal125 h) Prod.swap (ports115 f ∘ σ) ∧
      realizes128 ρ (mate115 (deal125 h) σ) x.val
  have ht (σ : space125 d n) :
      (if opp115 (deal125 h) Prod.swap (ports115 f ∘ σ)
        then (systems128 ρ d n σ : ℝ) else 0) =
      ∑ x, if E σ x then (1:ℝ) else 0 := by
    by_cases he : opp115 (deal125 h) Prod.swap (ports115 f ∘ σ)
    · rw [ite_eq_left he,systems128,dite_eq_left h,sum_boole]
      symm
      refine congrArg Nat.cast (card_bij (fun x _ => x.val) ?_ ?_ ?_)
      · exact fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.2⟩
      · exact fun _ _ _ _ hxy => Subtype.ext hxy
      intro y hy
      have hh := (mem_filter.mp hy).2
      exact ⟨⟨y,hh.1⟩,mem_filter.mpr ⟨mem_univ _,he,hh⟩,rfl⟩
    simp [he,E]
  simp_rw [ht]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_boole]
  refine congrArg (fun t : Finset (space125 d n) => (t.card:ℝ)) ?_
  ext σ
  simp only [conditioned130,E,mem_filter,mem_univ,true_and,realizes128,x.property]
  rfl

end PaperB.Overlap107
#print axioms PaperB.Overlap107.decorate130
