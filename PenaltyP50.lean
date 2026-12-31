module
public import MultiplicityP50

@[expose] public section

/-! Apply the product estimate to a directed cut, including both directions of overlapping edges. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 EnsembleY50 ScopeH50 CutsC50
open GraphY50 EdgesT50
namespace PenaltyP50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {G : Network V} {A B : Finset V} {D : Links V}
  {d n m : ℕ} {ℓ p a b u t : ℝ}

open CompareZ50 MultiplicityP50

def penalty (A B : Finset V) (e : V × V) :=
  if e ∈ keys (A ∪ B) then exp (-mult A B e / 32) else 1

lemma support (A B : Finset V) : supported (A ∪ B) (penalty A B) := by
  refine ⟨fun e => ?_,fun e h => ite_eq_right h⟩
  unfold penalty
  split
  · exact ⟨(exp_pos _).le,exp_le_one_iff.mpr (by linarith [(MultiplicityP50.range A B e).1])⟩
  exact ⟨zero_le_one,le_rfl⟩

lemma value (h : D ⊆ GraphY50.all V) (A B : Finset V) :
    weight (penalty A B) D = exp (-edges (graphOf D) A B / 32) := by
  rw [← total h,← sum_neg_distrib,Finset.sum_div,Real.exp_sum]
  refine prod_congr rfl fun e he => ?_
  by_cases hx : e ∈ keys (A ∪ B)
  · simp [penalty,hx]
  simp [penalty,hx,inside A B (h he) hx]

lemma price {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1/16) :
    15/16*x ≤ 1 - exp (-x) := by
  rw [exp_neg,le_sub_comm,inv_le_iff_one_le_mul₀ (exp_pos _)]
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp x)
    (show 0 ≤ 1-15/16*x by linarith)
  nlinarith [mul_le_mul_of_nonneg_right hy hx]

lemma sum (A B : Finset V) :
    15/16*(((A.card:ℝ)*B.card-B.card)/32) ≤
      ∑ e ∈ keys (A ∪ B), (1-penalty A B e) := by
  have h := MultiplicityP50.complete A B
  refine le_trans (b:=15/16*((∑ e ∈ keys (A ∪ B), mult A B e)/32)) (by linarith) ?_
  rw [Finset.sum_div,mul_sum]
  refine sum_le_sum fun e he => ?_
  rw [penalty,ite_eq_left he,neg_div]
  obtain ⟨h₁,h₂⟩ := MultiplicityP50.range A B e
  exact price (by linarith) (by linarith)

end PenaltyP50
#print axioms PenaltyP50.value
#print axioms PenaltyP50.sum
