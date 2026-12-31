module
public import Histogram115

@[expose] public section

/-! A sum over assignments with an arbitrary weight. The hypothesis
is pointwise and only needed on the chosen subset of assignments. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {I A : Type} [Fintype I] [Fintype A]

theorem aggregate115 [Nonempty I] (s : Finset (I → A)) (W : (I → A) → ℝ)
    {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ f ∈ s, W f ≤ C * exp (-(Fintype.card I:ℝ) * entropy (emp115 f))) :
    ∑ f ∈ s, W f ≤ ((Fintype.card I + 1:ℝ) ^ Fintype.card A) * C := by
  let R := s.image table115
  have ht : ∀ f ∈ s, table115 f ∈ R := fun f hf => mem_image_of_mem table115 hf
  have hR (t) (ht' : t ∈ R) :
      ∑ f ∈ s.filter (fun f => table115 f = t), W f ≤ C := by
    obtain ⟨g,_,rfl⟩ := mem_image.mp ht'
    let T := s.filter fun f => table115 f = table115 g
    have he (f) (hf : f ∈ T) : emp115 f = emp115 g := same_table115 (mem_filter.mp hf).2
    have hb := type_bound115 (empirical_law115 g) he
    have hw (f) (hf : f ∈ T) : W f ≤ C * exp (-(Fintype.card I:ℝ)*entropy (emp115 g)) :=
      (h f (mem_filter.mp hf).1).trans_eq (by rw [he f hf])
    refine le_trans (sum_le_sum hw) ?_
    rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ C *
      exp (-(Fintype.card I:ℝ)*entropy (emp115 g)))).trans_eq ?_
    rw [mul_left_comm,←exp_add,neg_mul,add_neg_cancel,exp_zero,mul_one]
  rw [←sum_fiberwise_of_maps_to ht W]
  refine le_trans (sum_le_sum hR) ?_
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hc
  exact_mod_cast number_tables115 s

end PaperB.Overlap107
#print axioms PaperB.Overlap107.aggregate115
