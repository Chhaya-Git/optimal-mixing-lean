module
public import FirstTight114

@[expose] public section

/-! Uniqueness at the uniform profile and the explicit gap whenever a
class proportion has a specified deviation from 1/q. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → ℝ} {P : Fin q → (Fin d → Fin q) → ℝ}

namespace OneProfile114
variable (D : OneProfile114 x P)
include D

theorem max_iff :
    onePhi114 x P = Draw84.rate d q ↔ x = oneFlat114 q ∧ P = oneWord114 d := by
  constructor
  · intro h
    exact ⟨funext (D.tight_x h.ge),D.tight_P h.ge⟩
  rintro ⟨rfl,rfl⟩
  exact one_product_phi114 D.large D.draws

theorem log_ratio :
    onePhi114 x P - Draw84.rate d q ≤
      (d:ℝ)/2 * ∑ a, x a * log ((1-x a)/(1-1/(q:ℝ))) := by
  have he (a : Fin q) :
      x a * log ((1-x a)/(1-1/(q:ℝ))) =
        x a * log (1-x a) - x a * log (1-1/(q:ℝ)) := by
    rcases (D.centre.nn a).eq_or_lt with ha|ha
    · simp [←ha]
    rw [log_div (D.single ha).1.ne' D.room.ne',mul_sub]
  simp_rw [he]
  rw [sum_sub_distrib,←sum_mul,D.centre.total,one_mul,Draw84.rate]
  linarith only [D.raw,D.vertex]

theorem outside {ε : ℝ} (hε : 0 ≤ ε) (hout : ∃ a, ε ≤ |x a-1/(q:ℝ)|) :
    onePhi114 x P ≤ Draw84.rate d q - (d:ℝ)/(2*(1-1/(q:ℝ)))*ε^2 := by
  obtain ⟨a,ha⟩ := hout
  have hs : ε^2 ≤ ∑ b, (x b-1/(q:ℝ))^2 := by
    refine le_trans ?_ (single_le_sum (f:=fun b => (x b-1/(q:ℝ))^2)
      (fun _ _ => sq_nonneg _) (mem_univ a))
    simpa only [sq_abs] using pow_le_pow_left₀ hε ha 2
  have hp := D.room
  have hh : 0 ≤ (d:ℝ)/(2*(1-1/(q:ℝ))) := by positivity
  linarith only [D.quadratic,mul_le_mul_of_nonneg_left hs hh]

theorem outside_exp {ε : ℝ} (hε : 0 ≤ ε) (hout : ∃ a, ε ≤ |x a-1/(q:ℝ)|) (n : ℕ) :
    exp (n*onePhi114 x P) ≤ exp (n*Draw84.rate d q) *
      exp (-(n:ℝ)*((d:ℝ)/(2*(1-1/(q:ℝ)))*ε^2)) := by
  rw [←exp_add]
  apply exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left (D.outside hε hout) (Nat.cast_nonneg (α:=ℝ) n)]

end OneProfile114
end PaperB.Overlap107
#print axioms PaperB.Overlap107.OneProfile114.max_iff
#print axioms PaperB.Overlap107.OneProfile114.log_ratio
#print axioms PaperB.Overlap107.OneProfile114.outside
#print axioms PaperB.Overlap107.OneProfile114.outside_exp
