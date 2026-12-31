module
public import Applied50

@[expose] public section

/-! Transfer a nonnegative test to its conditional prediction. The
coefficient of the variance is independent of the conditional list sizes. -/
noncomputable section
open scoped Classical
open Finset Real Rare44 Fibre44 Redraw48
open Draw44 (expect)
namespace Copy50
set_option maxHeartbeats 1600000
variable {Ω B : Type*} [Fintype Ω] {F Y Z : Ω → ℝ} {s t : Ω}

def unitTest (Y : Ω → ℝ) : Prop := ∀ s, 0 ≤ Y s ∧ Y s ≤ 1

omit [Fintype Ω] in
lemma indicator (J : Ω → Prop) : unitTest (fun s => ind (J s)) := by
  intro s
  simp only [ind]
  split_ifs <;> norm_num

lemma unit (X : Experiment Ω) (hY : unitTest Y) : unitTest (expect X Y) := by
  intro s
  refine ⟨sum_nonneg fun t _ => mul_nonneg (X.nonneg s t) (hY t).1,?_⟩
  exact (sum_le_sum fun t _ => mul_le_of_le_one_right (X.nonneg s t) (hY t).2).trans_eq
    (X.stochastic s)

lemma mono (X : Experiment Ω) (h : ∀ t, Y t ≤ Z t) (s : Ω) : expect X Y s ≤ expect X Z s :=
  sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (h t) (X.nonneg s t)

lemma const (L : Ω → B) (Y : Ω → ℝ) (h : L t = L s) :
    expect (redraw L) Y t = expect (redraw L) Y s := by
  simp only [Draw44.expect, redraw_P, size_congr L h, h]

lemma transfer (L : Ω → B) (F : Ω → ℝ) (hY : unitTest Y) :
    ∑ s, F s ^ 2 * Y s ≤
      2 * (∑ s, F s ^ 2 * expect (redraw L) Y s) + 2 * condVar (redraw L) F := by
  let X := redraw L
  rw [Product48.var_eq, Projection48.sq_loss, mul_sum,mul_sum, ← sum_add_distrib]
  rw [X.sum_eq (fun s => F s ^ 2 * Y s)]
  rw [X.sum_eq (fun t => 2 * (F t ^ 2 * expect X Y t) + 2 * (F t - expect X F t)^2)]
  refine sum_le_sum fun s _ => ?_
  let a := expect X F s
  let p := expect X Y s
  have h1 : a^2 ≤ ∑ t, X.P s t * F t^2 := by
    have h := Projection48.convex_sq (X.P s) (fun _ => 0) F (X.nonneg s) (X.stochastic s)
    simpa only [a,Draw44.expect,Flags.tot, mul_zero, sum_const_zero, sub_zero] using h
  have h2 : 0 ≤ p := (unit X hY s).1
  have h3 t : F t ^ 2 * Y t ≤ 2 * a ^ 2 * Y t + 2 * (F t - a)^2 := by
    linarith only [mul_nonneg (sq_nonneg (F t - 2*a)) (hY t).1,
      mul_le_of_le_one_right (sq_nonneg (F t - a)) (hY t).2]
  have h4 t : X.P s t * (2 * (F t ^ 2 * expect X Y t) + 2 * (F t - expect X F t)^2) =
      X.P s t * (2 * (F t ^ 2 * p) + 2 * (F t - a)^2) := by
    by_cases he : L t = L s
    · rw [show expect X Y t = p from const L Y he,show expect X F t = a from const L F he]
    simp [X,redraw_P,ind_neg he]
  rw [sum_congr rfl (fun t _ => h4 t)]
  refine le_trans (sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (h3 t) (X.nonneg s t)) ?_
  simp only [mul_add,sum_add_distrib,← mul_assoc, mul_right_comm (X.P s _) 2,
    mul_right_comm (X.P s _ * a ^ 2) 2]
  simp only [mul_right_comm (X.P s _) (a ^ 2), ← sum_mul]
  unfold p Draw44.expect at *
  linarith only [mul_le_mul_of_nonneg_right h1 h2]

end Copy50
#print axioms Copy50.transfer
