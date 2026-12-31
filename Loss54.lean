module
public import Atom54

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Rare44 Redraw48 Moves49 Rates49 Lift52
open SparseS50 SourceB50 SelectS50 Incoming50 BulkB50 JointB50
namespace Background54
set_option maxHeartbeats 1500000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
    {b u P R T ℓ : ℝ} {x : V} {i : C} {s t : LState G L}

open Cells51
variable (f : LState G L → ℝ)

lemma row (hb : 0 < b) (h : b ≤ u) (s : LState G L) :
    ∑ i, E f u b i s ≤ ∑ v, ∑ t ∈ choices v s, rate u v s * (f t - f s)^2 := by
  unfold E
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  simp_rw [sq (v f u s _ x)]
  rw [← sum_div,ip,sum_div]
  refine sum_le_sum fun t ht => ?_
  rw [sum_eq_single_of_mem t ht]
  · simp only [ite_true, Moment50.cross]
    rw [div_le_iff₀ (rate_pos hb x s)]
    have h' := mul_le_mul_of_nonneg_left (lower hb h x s)
      (mul_nonneg (nn u x s) (sq_nonneg (f t - f s)))
    linarith only [h']
  · intro r hr e
    have hn : t.1.val x ≠ r.1.val x := fun eq =>
      e (same_colour ((mem_choices x s t).mp ht) ((mem_choices x s r).mp hr) eq).symm
    exact ite_eq_right hn


theorem loss (hb : 0 < b) (hu : b ≤ u) (ht : b ≤ T*ℓ)
    (hl : 10 ≤ ℓ) (hr : 1 ≤ R) (hp : R*(1+b) ≤ ℓ)
    (hd : ∀ x, ((G.nb x).card : ℝ) ≤ exp ℓ) :
    (∑ i, ∑ t, residual i b t * charge f u b T ℓ i t) ≤ SourceB50.loss u R ℓ T f := by
  have e := sum_le_sum (s:=univ) fun i _ =>
    sum_le_sum (s:=univ) fun t _ => atom f hb ht hl hr hp hd u i t
  simp_rw [sum_av] at e
  refine e.trans ?_
  rw [sum_comm]
  refine sum_le_sum fun s _ => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (row f hb hu s) (ind_nonneg _)
#print axioms loss
end Background54
