module
public import Force128
public import Edge128
public import Mean128
public import Limit128

@[expose] public section

/-! The ordinary pairing model has the predicted mean for each fixed cycle length. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter

theorem first128 (d j : ℕ) (hd : 0 < d) :
    Tendsto (fun n => ∑ σ, pairLaw125 d n σ * (counts127 d n σ j : ℝ))
      (evenSizes115 d) (nhds (means125 d j)) := by
  refine (limit128 d (j+1) hd (by omega)).congr' ?_
  filter_upwards [even_eventually125 d] with n h
  symm
  have he := Nat.two_mul_div_two_of_even h
  refine mean128 h _ ?_
  intro x hx
  have hh := force128 (deal125 h) (edges128 hx)
  rw [chance128,he] at hh
  rw [←hh]
  congr 3
  all_goals try exact Subsingleton.elim _ _
  ext σ
  simp only [mem_filter,mem_univ,true_and]
  exact runs_iff128 hx _

end PaperB.Overlap107
#print axioms PaperB.Overlap107.first128
