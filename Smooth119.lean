module
public import Tail119

@[expose] public section

/-! A widened telescoping bound. The estimate holds for real scale L and any grid index j. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

theorem smooth_tail119 {a L : ℝ} (ha : 0 < a) (hL : 1 ≤ L) (j : ℕ) :
    exp (-a * (j:ℝ)^2/L^2) ≤ (4 + 4/a) * L^2 *
      (1/((j:ℝ)+L) - 1/((j:ℝ)+L+1)) := by
  have hp : 0 < L := by linarith only [hL]
  have h₁ := add_one_le_exp (a * (j:ℝ)^2/L^2)
  have h₂ : (0:ℝ) < a*j^2/L^2 + 1 := by positivity
  rw [neg_mul,neg_div,exp_neg,←one_div]
  refine (one_div_le_one_div_of_le h₂ h₁).trans ?_
  have hu : ((j:ℝ)+L)*(j+L+1) ≤ 4*((j:ℝ)^2+L^2) := by
    have ht : 0 ≤ ((j:ℝ)+L)*((j:ℝ)+L-1) :=
      mul_nonneg (by positivity) (by linarith only [hL,Nat.cast_nonneg (α:=ℝ) j])
    linarith only [ht,sq_nonneg ((j:ℝ)-L)]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hu ha.le,sq_nonneg (a*j),sq_nonneg L]

theorem smooth_sum119 {a L : ℝ} (ha : 0 < a) (hL : 1 ≤ L) (m : ℕ) :
    (∑ j ∈ range m, exp (-a * (j:ℝ)^2/L^2)) ≤ (4 + 4/a)*L := by
  have hp : 0 < L := by linarith only [hL]
  have ht (n : ℕ) : (∑ j ∈ range n, (1/((j:ℝ)+L) - 1/((j:ℝ)+L+1))) =
      1/L - 1/((n:ℝ)+L) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,ih,Nat.cast_succ,show (n:ℝ)+1+L = n+L+1 by ring]
      ring
  have h := sum_le_sum (s:=range m) fun j _ => smooth_tail119 ha hL j
  rw [←mul_sum,ht] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity))
    (by positivity)).trans_eq ?_)
  field_simp

end PaperB.Overlap107
#print axioms PaperB.Overlap107.smooth_tail119
#print axioms PaperB.Overlap107.smooth_sum119
