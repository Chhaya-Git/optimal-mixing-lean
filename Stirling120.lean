module
public import Mathlib.Analysis.SpecialFunctions.Stirling

@[expose] public section

/-! A logarithmic factorial remainder, including the conventions at
empty cells. The full range fits into the fixed interval [0,1]. -/
noncomputable section
open scoped Topology Real
namespace PaperB.Overlap107
open Real Stirling Filter
set_option maxHeartbeats 1000000

def rem120 (n : ℕ) : ℝ :=
  Real.log (n.factorial:ℝ) - ((n:ℝ)*Real.log n - n + Real.log n/2)

theorem rem_zero120 : rem120 0 = 0 := by simp [rem120]

theorem rem_eq120 {n : ℕ} (hn : 0 < n) :
    rem120 n = log (stirlingSeq n) + log 2/2 := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  rw [rem120,log_stirlingSeq_formula,log_mul (by norm_num) hn'.ne',
    log_div hn'.ne' (exp_pos 1).ne',log_exp]
  ring

theorem stirling120 : Tendsto rem120 atTop (nhds (Real.log (2*Real.pi)/2)) := by
  have he : log (2*π)/2 = log (√π) + log 2/2 := by
    rw [log_sqrt pi_pos.le,log_mul (by norm_num) pi_pos.ne']
    ring
  rw [he]
  refine ((tendsto_stirlingSeq_sqrt_pi.log (by positivity)).add_const (log 2/2)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (rem_eq120 hn).symm

theorem rem_interval120 (n : ℕ) : 0 ≤ rem120 n ∧ rem120 n ≤ 1 := by
  cases n with
  | zero => simp [rem_zero120]
  | succ n =>
    rw [rem_eq120 (Nat.succ_pos n)]
    have hu : log (stirlingSeq (n+1)) ≤ log (stirlingSeq 1) :=
      log_stirlingSeq'_antitone (Nat.zero_le n)
    rw [stirlingSeq_one,log_div (exp_pos _).ne' (by positivity),
      log_exp,log_sqrt (by norm_num)] at hu
    constructor
    · linarith only [log_stirlingSeq_bounded_by_constant n]
    linarith only [hu]

theorem stirling_bound120 : ∃ C : ℝ, 0 < C ∧ ∀ n, |rem120 n| ≤ C := by
  refine ⟨1,zero_lt_one,fun n => ?_⟩
  rw [abs_of_nonneg (rem_interval120 n).1]
  exact (rem_interval120 n).2


/-- A quantitative remainder estimate for nonempty cells. -/
theorem stirling_error120 {n : ℕ} (hn : 0 < n) :
    0 ≤ rem120 n - log (2*π)/2 ∧ rem120 n - log (2*π)/2 ≤ 1/(12*n) := by
  constructor
  · unfold rem120
    linarith only [le_log_factorial_stirling hn.ne']
  have hm : Monotone (fun k : ℕ => rem120 k - (1/12:ℝ)/k) := by
    refine monotone_nat_of_le_succ fun k => ?_
    rcases Nat.eq_zero_or_pos k with hk|hk
    · norm_num [hk,rem120]
    rw [rem_eq120 hk,rem_eq120 (Nat.succ_pos k),Nat.cast_add,Nat.cast_one]
    have he : 1/(12*(k:ℝ)*(k+1)) = 1/12/k - 1/12/((k:ℝ)+1) := by
      have hkp : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
      field_simp
      ring
    linarith only [log_stirlingSeq_sdiff_le k,he]
  have hu := hm.ge_of_tendsto (stirling120.sub
    (tendsto_const_div_atTop_nhds_zero_nat (1/12:ℝ))) n
  rw [sub_zero,div_div] at hu
  linarith only [hu]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.rem_zero120
#print axioms PaperB.Overlap107.rem_eq120
#print axioms PaperB.Overlap107.stirling120
#print axioms PaperB.Overlap107.rem_interval120
#print axioms PaperB.Overlap107.stirling_bound120
#print axioms PaperB.Overlap107.stirling_error120
