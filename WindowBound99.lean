module
public import Mean99

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Clear97
open Finset Redraw93 Real Penalty87 Flags.Secant.Adaptive Relation
set_option maxHeartbeats 1500000
variable {V C : Type*} {G : Network V} {B : Finset C} {S U : Finset V}
    {d q j p h : ℕ} {ℓ C₀ : ℝ}

/-- An upper bound for the window parameter, common to all eligible q. -/
theorem window99 {n : ℕ} (H : ScopeH50.Data n d ℓ) (hq : eligible d ℓ q) :
    (q:ℝ)*exp (-((d:ℝ)/q)) ≤ 2*ℓ := by
  have hp := H.hℓ
  have hq₀ : 0 < (q:ℝ) := Nat.cast_pos.mpr (by have := hq.1; omega)
  have hlog := (DensityM50.logarithm H).1
  have hdz : ℓ-2*log ℓ ≤ (d:ℝ)/q := by
    have hhalf : 1/10 ≤ log 2 := by
      have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)< (2:ℝ)⁻¹)
      rw [log_inv] at h
      linarith
    linarith only [(abs_le.mp hq.2.1).1,hhalf]
  have hr : ℓ/2 ≤ (d:ℝ)/q := by linarith only [hdz,(DensityM50.logarithm H).2,hlog]
  have he : (d:ℝ)*exp (-((d:ℝ)/q)) ≤ ℓ^2 := by
    calc
      _ = exp (ℓ+ -((d:ℝ)/q)) := by rw [exp_add,H.log]
      _ ≤ exp (2*log ℓ) := exp_le_exp.mpr (by linarith only [hdz])
      _ = ℓ^2 := by rw [two_mul,exp_add,exp_log hp,sq]
  apply le_of_mul_le_mul_left _ hp
  linarith only [he,mul_le_mul_of_nonneg_right ((le_div_iff₀ hq₀).mp hr)
    (exp_pos (-((d:ℝ)/q))).le]

end PaperB.Clear97
#print axioms PaperB.Clear97.window99
