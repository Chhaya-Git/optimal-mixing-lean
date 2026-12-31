module
public import Negative51

@[expose] public section

/-! Express the compatible-graph penalty as one adjacency form per colour.
On the diagonal the inner product retains just identical changes. -/
noncomputable section
open scoped Classical
open Real Finset PaperB Pins50 Moment50 Moves49 Rates49 Independent44

namespace Cells51
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
    {u : ℝ} (f : LState G L → ℝ)

def v (u : ℝ) (s : LState G L) (i : C) (x : V) :=
  ∑ t ∈ choices x s, if t.1.val x = i then rate u x s * (f t - f s) else 0

lemma ip (s : LState G L) (x y : V) :
    (∑ i, v f u s i x * v f u s i y) =
      ∑ t ∈ choices x s, ∑ r ∈ choices y s,
        if t.1.val x = r.1.val y then cross u f x y s t r else 0 := by
  unfold v
  simp_rw [sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  simp only [ite_mul, zero_mul]
  rw [Fintype.sum_ite_eq]
  by_cases h : t.1.val x = r.1.val y <;> simp [h, Ne.symm, cross]

theorem decomp (u : ℝ) :
    conflict u f = ∑ s, ∑ i, ∑ x, ∑ y ∈ G.nb x, v f u s i x * v f u s i y := by
  unfold conflict
  conv_rhs =>
    arg 2; ext s; rw [sum_comm]; arg 2; ext x; rw [sum_comm]
  simp_rw [ip]
  rw [sum_comm (f := fun s x => ∑ y ∈ G.nb x, ∑ t ∈ choices x s, ∑ r ∈ choices y s,
    if t.1.val x = r.1.val y then cross u f x y s t r else 0)]
  exact sum_congr rfl fun x _ => sum_comm

theorem diag (hu : 0 < u) :
    (∑ s, ∑ i, ∑ x, v f u s i x ^ 2) ≤ (1/u) * energy u f := by
  unfold energy
  rw [mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun x _ => ?_
  simp_rw [sq (v f u s _ x)]
  rw [ip, mul_sum]
  refine sum_le_sum fun t ht => ?_
  rw [sum_eq_single_of_mem t ht]
  · simp only [ite_true, cross]
    have h : rate u x s ≤ 1/u := one_div_le_one_div_of_le hu (le_max_left _ _)
    have h' := mul_le_mul_of_nonneg_right h
      (mul_nonneg (nn u x s) (sq_nonneg (f t - f s)))
    linarith only [h']
  · intro r hr e
    have h : t.1.val x ≠ r.1.val x := fun eq =>
      e (same_colour ((mem_choices x s t).mp ht) ((mem_choices x s r).mp hr) eq).symm
    exact ite_eq_right h

theorem crude {d : ℝ} (hd : 0 ≤ d) (hs : Centred45.residual G d) (U : Finset V)
    (hu : 0 < u) (g : LState (free G U) L → ℝ) :
    -(10 * √d) * ((1/u) * energy u g) ≤ conflict u g := by
  rw [decomp]
  exact le_trans (mul_le_mul_of_nonpos_left (diag g hu) (neg_nonpos.mpr (by positivity)))
    (Negative51.sum_restricted hd hs U (v g u))
end Cells51
#print axioms Cells51.crude
