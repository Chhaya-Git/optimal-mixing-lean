module
public import Graph69

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Moment70
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open Rare44 ScopeH50 CutsC50 GraphY50 EdgesT50
open CompareZ50 MultiplicityP50
variable {G : Network V} {A B S T : Finset V} {D : Links V}
  {d n m k p j : ℕ} {ℓ a b u t v ε : ℝ}


def damp (L : ℝ) (A B : Finset V) (e : V × V) :=
  if e ∈ keys (A ∪ B) then exp (-L * mult A B e) else 1

lemma support (hl : 0 ≤ L) (A B : Finset V) : supported (A ∪ B) (damp L A B) := by
  refine ⟨fun e => ?_,fun e h => ite_eq_right h⟩
  unfold damp
  split
  · exact ⟨(exp_pos _).le,exp_le_one_iff.mpr (by
      rw [neg_mul];exact neg_nonpos.mpr (mul_nonneg hl (MultiplicityP50.range A B e).1))⟩
  exact ⟨zero_le_one,le_rfl⟩

lemma value (h : D ⊆ GraphY50.all V) (A B : Finset V) :
    weight (damp L A B) D = exp (-L * edges (graphOf D) A B) := by
  rw [← total h,mul_sum,Real.exp_sum]
  refine prod_congr rfl fun e he => ?_
  by_cases hx : e ∈ keys (A ∪ B)
  · simp [damp,hx]
  simp [damp,hx,inside A B (h he) hx]

lemma price {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 2*L) :
    (1-2*L)*x ≤ 1 - exp (-x) := by
  by_cases hi : 1 ≤ 2*L
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) hx)
      (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith)))
  have hz : 0 ≤ 1-(1-2*L)*x := by nlinarith
  rw [exp_neg,le_sub_comm,inv_le_iff_one_le_mul₀ (exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) hz)
  have h : 0 ≤ L := by linarith
  nlinarith only [mul_le_mul_of_nonneg_right hy hx,mul_nonneg h (sq_nonneg x)]

lemma loss (hl : 0 ≤ L) (hh : 2*L ≤ 1) (A B : Finset V) :
    (1-2*L)*(L*((A.card:ℝ)*B.card-B.card)) ≤
      ∑ e ∈ keys (A ∪ B), (1-damp L A B e) := by
  have h := MultiplicityP50.complete A B
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h hl) (sub_nonneg.mpr hh)) ?_
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun e he => ?_
  rw [damp,ite_eq_left he,neg_mul]
  obtain ⟨h₁,h₂⟩ := MultiplicityP50.range A B e
  exact price (mul_nonneg hl h₁) (by nlinarith)
#print axioms loss
end Moment70
