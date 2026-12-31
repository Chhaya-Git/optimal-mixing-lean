module
public import Stirling120

@[expose] public section

/-! The pairing factorial ratio in logarithmic form. Terms for
unoccupied cells vanish exactly under the convention log 0 = 0. -/
noncomputable section
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1400000
variable {B : Type} [Fintype B]

def corr120 (n : ℕ) : ℝ := Real.log (n:ℝ)/2 + rem120 n

theorem corr_zero120 : corr120 0 = 0 := by simp [corr120,rem_zero120]

theorem corr_le120 {m k : ℕ} (hm : 0 < m) (hk : k ≤ m) :
    corr120 k ≤ Real.log (m:ℝ)/2 + 1 := by
  have hlog : Real.log (k:ℝ) ≤ Real.log (m:ℝ) := by
    rcases Nat.eq_zero_or_pos k with rfl|h
    · rw [Nat.cast_zero,log_zero]
      exact log_nonneg (by exact_mod_cast (show 1 ≤ m from hm))
    exact log_le_log (Nat.cast_pos.mpr h) (by exact_mod_cast hk)
  exact add_le_add (div_le_div_of_nonneg_right hlog (by norm_num)) (rem_interval120 k).2

theorem corr_factorial120 (k : ℕ) :
    Real.log (k.factorial:ℝ) = (k:ℝ)*Real.log k - k + corr120 k := by
  rw [corr120,rem120]
  ring

theorem factorial120 {m : ℕ} (hm : 0 < m) (k : B → ℕ) (hk : ∑ b, k b = m) :
    Real.log ((2:ℝ)^m * m.factorial * (∏ b, ((k b).factorial:ℝ)) / (2*m).factorial) =
      -(m:ℝ)*Real.log (2*(m:ℝ)) + (∑ b, (k b:ℝ)*Real.log (k b:ℝ)) +
      (∑ b, corr120 (k b)) - Real.log 2/2 + rem120 m - rem120 (2*m) := by
  have hp : ∀ b, 0 < ((k b).factorial:ℝ) := fun b => Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hprod : 0 < ∏ b, ((k b).factorial:ℝ) := prod_pos fun b _ => hp b
  have hs : ∑ b, Real.log ((k b).factorial:ℝ) =
      (∑ b, (k b:ℝ)*Real.log (k b:ℝ)) - m + ∑ b, corr120 (k b) := by
    simp only [corr_factorial120,sum_add_distrib,sum_sub_distrib,←Nat.cast_sum,hk]
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) hprod.ne',
    log_mul (by positivity) (by positivity),log_pow,log_prod (fun b _ => (hp b).ne'),hs,
    corr_factorial120 m,corr_factorial120 (2*m)]
  simp only [corr120]
  rw [
    Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) hm'.ne']
  ring

end PaperB.Overlap107
#print axioms PaperB.Overlap107.corr_zero120
#print axioms PaperB.Overlap107.corr_le120
#print axioms PaperB.Overlap107.corr_factorial120
#print axioms PaperB.Overlap107.factorial120
