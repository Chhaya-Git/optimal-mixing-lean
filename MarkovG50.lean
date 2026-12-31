module
public import SizeG50

@[expose] public section

/-! Markov's inequality for the number of vertices where a graph property fails. -/
noncomputable section
open scoped Classical
open Finset Real PaperB EdgesT50 GraphY50 DegreeY50 SliceY50 Shape45 EnsembleY50
namespace MarkovG50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {D F : Links V} {G : Network V}
  {T A B : Finset V} {a b g x y z w v : V} {d n k t m : ℕ} {ℓ : ℝ}

open Rare44

lemma indicator (d : ℕ) (Q : Network V → Prop) :
    uniform d Q = (∑ G ∈ ensemble V d, ind (Q G))/(ensemble V d).card := by
  have he : (((ensemble V d).filter Q).card:ℝ) =
      ∑ G ∈ (ensemble V d).filter Q, (1:ℝ) := by simp
  rw [uniform,he,sum_filter]
  congr 1

theorem markov (d : ℕ) (P : Network V → V → Prop) {a : ℝ} (ha : 0 < a) :
    uniform d (fun G => a < mass (P G)) ≤
      (∑ v, uniform d (fun G => P G v))/a := by
  rw [le_div_iff₀ ha,indicator]
  simp_rw [indicator]
  rw [div_mul_eq_mul_div,← sum_div,sum_comm,sum_mul]
  refine div_le_div_of_nonneg_right (sum_le_sum fun G _ => ?_) (Nat.cast_nonneg _)
  by_cases h : a < mass (P G)
  · rw [ind_pos h,one_mul]
    exact h.le
  rw [ind_neg h,zero_mul]
  exact sum_nonneg fun _ _ => ind_nonneg _

end MarkovG50
#print axioms MarkovG50.markov
