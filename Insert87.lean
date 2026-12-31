module
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section
noncomputable section
namespace PaperB.Penalty87
open Finset Real

/-- After conditioning on the name, a flexible singleton loses this
fraction of its weight. Lean division returns zero at zero mass. -/
def loss (u v : ℝ) := (1 - exp (-1)) * u / v

theorem loss_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ loss u v := by
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (by norm_num))) hu) hv

theorem loss_le_one {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) :
    loss u v ≤ 1 := by
  rcases (hu.trans hv).eq_or_lt with he | ht
  · simp [loss, ← he]
  exact (div_le_one ht).mpr ((sub_one_mul_le _ _).trans hv)
where
  sub_one_mul_le (a b : ℝ) (hb : 0 ≤ b := by assumption) :
      (1 - exp a) * b ≤ b := by
    rw [sub_mul, one_mul]
    exact sub_le_self _ (mul_nonneg (exp_pos _).le hb)

theorem loss_cancel {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) :
    loss u v * v = (1 - exp (-1)) * u := by
  rcases (hu.trans hv).eq_or_lt with he | ht
  · have hz : u = 0 := by linarith
    simp [hz,loss]
  exact div_mul_cancel₀ _ ht.ne'

/-- Iterate one-coordinate comparisons. W(S) is the mean weight
requiring all names and penalising the singletons of S. J(S,i)
is the same mean restricted to seeing i exactly once. -/
theorem insert_penalties {α : Type*} [DecidableEq α] (s : Finset α)
    (d : ℕ) (u v : α → ℝ) (W : Finset α → ℝ) (J : Finset α → α → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, u i ≤ v i)
    (hw : ∀ S, 0 ≤ W S)
    (step : ∀ S i, i ∉ S →
        W (insert i S) = W S - loss (u i) (v i) * J S i)
    (lower : ∀ S i, i ∉ S →
        (d:ℝ) * v i * (1-v i)^(d-1) * W S ≤ J S i) :
    W s ≤ W ∅ * exp (-(1-exp (-1)) * ∑ i ∈ s, (d:ℝ)*u i*(1-v i)^(d-1)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    let t := -(1-exp (-1)) * ((d:ℝ)*u i*(1-v i)^(d-1))
    have hl := mul_le_mul_of_nonneg_left (lower S i hi)
      (loss_nonneg (hu i) ((hu i).trans (hv i)))
    have hstep : W (insert i S) ≤ W S * (t+1) := by
      rw [step S i hi]
      apply (sub_le_sub_left hl (W S)).trans_eq
      unfold t
      linear_combination -(d:ℝ)*(1-v i)^(d-1)*W S * loss_cancel (hu i) (hv i)
    rw [sum_insert hi, mul_add, exp_add, mul_comm (exp t), ← mul_assoc]
    exact hstep.trans ((mul_le_mul_of_nonneg_left (add_one_le_exp t) (hw S)).trans
      (mul_le_mul_of_nonneg_right ih (exp_pos t).le))

end PaperB.Penalty87
#print axioms PaperB.Penalty87.loss_le_one
#print axioms PaperB.Penalty87.insert_penalties
