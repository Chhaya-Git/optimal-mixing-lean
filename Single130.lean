module
public import Main127

@[expose] public section

/-! Extract a single factorial moment from the mixed moments, then
sum these moments over a fixed prefix of cycle lengths. -/
noncomputable section
namespace PaperB.Overlap107
open Filter Finset
set_option maxHeartbeats 1600000

theorem coordinate130 {d : ℕ} (ho : ordinary127 d) {k : ℕ} (m : ℕ) (i : Fin k) :
    Tendsto (fun n => ∑ σ, pairLaw125 d n σ *
      ((counts127 d n σ i.val).descFactorial m : ℝ))
      (evenSizes115 d) (nhds ((means125 d i.val)^m)) := by
  let r := fun j : Fin k => if j = i then m else 0
  have ht (y : Fin k → ℕ) : (∏ j, ((y j).descFactorial (r j):ℝ)) =
      ((y i).descFactorial m : ℝ) := by
    rw [prod_eq_single_of_mem i (mem_univ _)]
    · simp [r]
    intro j _ hj
    simp [r,hj]
  have he : (∏ j : Fin k, (means125 d j.val)^(r j)) = (means125 d i.val)^m := by
    rw [prod_eq_single_of_mem i (mem_univ _)]
    · simp [r]
    intro j _ hj
    simp [r,hj]
  have h := ho k r
  simp only [ht,he,prefix125] at h
  exact h

theorem single130 {d : ℕ} (ho : ordinary127 d) (k m : ℕ) :
    Tendsto (fun n => ∑ σ, pairLaw125 d n σ *
      (1 + ∑ i : Fin k, ((counts127 d n σ i.val).descFactorial m : ℝ)))
      (evenSizes115 d) (nhds (1 + ∑ i : Fin k, (means125 d i.val)^m)) := by
  have he := tendsto_finsetSum (univ : Finset (Fin k)) fun i _ => coordinate130 ho m i
  refine (he.const_add 1).congr fun n => ?_
  have ht : ∑ σ, pairLaw125 d n σ = 1 := (uniform_law125 (space125 d n)).total
  simp only [mul_add,mul_one,mul_sum,sum_add_distrib,ht]
  rw [sum_comm]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.coordinate130
#print axioms PaperB.Overlap107.single130
