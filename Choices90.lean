module
public import Trim90

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Penalty87
open Finset Real
variable {V α : Type*} [Fintype V] [DecidableEq α]

/-- Count sets of tested vertices by charging their complements. -/
theorem candidate_count (c : V → α) (blank : α) (K : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ((candidateSets c blank K).card : ℝ) ≤
      exp (r*((Fintype.card V : ℝ)-K) + Fintype.card V*exp (-r)) := by
  let W := candidateSets c blank K
  let e : Equiv.Perm (Finset V) := Function.Involutive.toPerm _ compl_involutive
  have hu : (∑ Y : Finset V, exp (-r * Yᶜ.card)) ≤ exp (Fintype.card V * exp (-r)) := by
    exact (Equiv.sum_comp e (fun Y => exp (-r * Y.card))).trans_le (UnionH50.subsets V r)
  let A := r*((Fintype.card V : ℝ)-K)
  have h1 (Y) (hy : Y ∈ W) : (1 : ℝ) ≤ exp A * exp (-r * Yᶜ.card) := by
    have hk := (mem_filter.mp hy).2.2
    have hc : (Yᶜ.card:ℝ) + Y.card = Fintype.card V := by exact_mod_cast card_compl_add_card Y
    rw [← exp_add,one_le_exp_iff]
    unfold A
    linarith only [mul_le_mul_of_nonneg_left hk hr,congrArg (r * ·) hc]
  have hs := sum_le_sum h1
  rw [sum_const,nsmul_eq_mul,mul_one,← mul_sum] at hs
  rw [exp_add]
  exact hs.trans (mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg
    (subset_univ W) (fun Y _ _ => (exp_pos (-r * Yᶜ.card)).le)).trans hu) (exp_pos _).le)

theorem sum_tested_sets [Fintype α] (d : ℕ) (c : V → α) (blank : α)
    (F : Finset V) {K W ℓ : ℝ} (hl : 0 < ℓ) :
    EnsembleY50.uniform d (truncatedEvent d c blank F K W ℓ) ≤
      ∑ Y ∈ candidateSets c blank (K-W),
        EnsembleY50.uniform d (profileEvent d c blank F Y (W*ℓ)) :=
  UnionH50.union d _ _ (trim_event d c blank F hl)

end PaperB.Penalty87
#print axioms PaperB.Penalty87.candidate_count
#print axioms PaperB.Penalty87.sum_tested_sets
