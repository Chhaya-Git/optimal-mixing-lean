module
public import Miss96

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Rare44 Real Penalty87
variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    {s t : V → C} {G : Network V} {blank : C} {A : V → Finset C}
    {Z S : Finset V} {m u : ℝ} {x : V}

private lemma log_two96 : log 2 ≤ 3/4 := by
  have h := log_le_log (by norm_num : (0:ℝ) < 2)
    (by norm_num : (2:ℝ) ≤ (23/20 : ℝ)^5)
  rw [log_pow] at h
  norm_num at h
  linarith only [h, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 23/20)]


/- One guaranteed colour shifts both threshold and mean. -/
omit [DecidableEq C] in
theorem plus_tail (qs : List (Coupon.Draw C)) (T : Finset C)
    (hu : 0 ≤ u) (h : 2*u ≤ 1 + ∑ i ∈ T, Coupon.miss qs i) :
    Coupon.run (Coupon.small (u-1)) qs T ≤ exp (-(u/4)) := by
  have hlo : 1/2 ≤ log (2:ℝ) := by
    have ha := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [log_inv] at ha
    linarith
  refine (Coupon.lower_tail qs T _ (log_nonneg (by norm_num : (1:ℝ) ≤ 2))).trans
    (exp_le_exp.mpr ?_)
  rw [exp_neg,exp_log (by norm_num : (0:ℝ) < 2)]
  linarith only [h,hlo,mul_le_mul_of_nonneg_right log_two96 hu]

theorem grid_short (ha : A x = univ) (hu : 0 ≤ u)
    (hb : 2*u ≤ meanSize G blank A Z m x s) :
    grid G blank A Z m x s (fun t => ind (short G blank A u t x)) ≤ exp (-(u/4)) := by
  rw [grid_mean ha] at hb
  refine le_trans ?_ (plus_tail _ _ hu hb)
  rw [← grid_coupon]
  unfold grid Rule.expect
  apply average_mono
  intro t
  by_cases ht : short G blank A u t x
  · rw [ind_pos ht, Coupon.small]
    unfold short size alternatives at ht
    rw [ha,inter_univ,Nat.cast_add,Nat.cast_one] at ht
    rw [ite_eq_left (by linarith)]
  · rw [ind_neg ht, Coupon.small]
    split <;> norm_num

theorem grid_indicator (ha : A x = univ) (hu : 0 ≤ u) :
    ind (short G blank A u s x ∧ 2*u ≤ meanSize G blank A Z m x s) ≤
      gridError G blank A Z m u x s + exp (-(u/4)) := by
  by_cases hb : 2*u ≤ meanSize G blank A Z m x s
  · simp only [gridError,high, hb,and_true,ind_pos True.intro,mul_one]
    linarith only [grid_short ha hu hb]
  · simp only [gridError,high,hb,and_false,ind_neg not_false,mul_zero,zero_add]
    exact (exp_pos _).le

end PaperB.Redraw93
#print axioms PaperB.Redraw93.plus_tail
#print axioms PaperB.Redraw93.grid_short
#print axioms PaperB.Redraw93.grid_indicator
