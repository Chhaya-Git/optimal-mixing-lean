module
public import SupportX50

@[expose] public section

/-! Expand the tilted edge product over subsets and interchange the two finite sums. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 EnsembleY50 ScopeH50 CutsC50
open GraphY50 EdgesT50 ExtraI50
namespace ExpandX50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {G : Network V} {A B : Finset V} {D F : Links V}
  {x y : V} {d n m : ℕ} {ℓ p a b u t : ℝ}
open StepX50

def tilt (D : Links V) (w : V × V → ℝ) (G : Network V) :=
  ∏ e ∈ D ∩ encode G, (1 + w e)

lemma expand (D : Links V) (w : V × V → ℝ) (G : Network V) :
    tilt D w G = ∑ F ∈ D.powerset, if contains F G then ∏ e ∈ F, w e else 0 := by
  have he : D.powerset.filter (fun F => contains F G) = (D ∩ encode G).powerset := by
    ext F
    rw [mem_filter,mem_powerset,mem_powerset,contains]
    exact ⟨fun h => subset_inter h.1 h.2,fun h =>
      ⟨h.trans inter_subset_left,h.trans inter_subset_right⟩⟩
  rw [tilt,prod_one_add,← sum_filter,he]

lemma total (d : ℕ) (D : Links V) (w : V × V → ℝ) :
    (∑ G ∈ ensemble V d, tilt D w G) / (ensemble V d).card =
      ∑ F ∈ D.powerset, uniform d (contains F) * ∏ e ∈ F, w e := by
  simp only [expand]
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun F _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,uniform,div_mul_eq_mul_div]

theorem transform (H : Data (Fintype.card V) d ℓ) (ha : 64*A.card ≤ Fintype.card V)
    {w : V × V → ℝ} (hw : ∀ e, 0 ≤ w e) :
    (∑ G ∈ ensemble V d, tilt (keys A) w G) / (ensemble V d).card ≤
      exp (density (Fintype.card V) d * ∑ e ∈ keys A, w e) := by
  let r := density (Fintype.card V) d
  have hr : 0 ≤ r := by unfold r density; positivity
  have he : (∏ e ∈ keys A, (1+r*w e)) ≤ ∏ e ∈ keys A, exp (r*w e) := by
    refine prod_le_prod₀ (fun e _ => add_nonneg zero_le_one (mul_nonneg hr (hw e))) ?_
    intro e _
    rw [add_comm]
    exact add_one_le_exp _
  rw [← exp_sum,← mul_sum,prod_one_add] at he
  rw [total]
  refine le_trans (sum_le_sum ?_) he
  intro F hF
  rw [prod_mul_distrib,prod_const]
  exact mul_le_mul_of_nonneg_right (SupportX50.bound H ha (mem_powerset.mp hF))
    (prod_nonneg fun e _ => hw e)

end ExpandX50
#print axioms ExpandX50.transform
