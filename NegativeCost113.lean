module
public import Axis113

@[expose] public section

/-! Price of the error made when retaining the signed linear term for
a nonpositive cell. The lower bound on each required line is enough. -/
noncomputable section
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {ℓ r p s : ℝ}

theorem Scale.negative_cost113 (H : Scale (d+2) q ℓ r)
    (hp : 0 ≤ p) (hs : 0 ≤ s)
    (hi : |((q:ℝ)-1)*p-1| ≤ tol q) (hj : |((q:ℝ)-1)*s-1| ≤ tol q) :
    let n := ((d+2:ℕ):ℝ)
    let m := n * (exp (-n*p) * exp (-n*s))
    m ≤ tol q/24 ∧ m * (fine112 q ℓ + (q:ℝ)^(-(2/3):ℝ)) ≤ tol q/(8*q) ∧
      0 ≤ 1-fine112 q ℓ-(q:ℝ)^(-(2/3):ℝ) := by
  let n := ((d+2:ℕ):ℝ)
  let m := n * (exp (-n*p) * exp (-n*s))
  change m ≤ _ ∧ m * _ ≤ _ ∧ _
  have hq := H.qp
  have hl : 0 < ℓ := by linarith only [H.lp]
  have hn : 0 < n := by unfold n; positivity
  have hm : 0 < m := by unfold m; positivity
  have ht := H.tol_bounds.1
  have hn' : log n ≤ log ℓ + log (q:ℝ) := by
    rw [←log_mul hl.ne' hq.ne']
    exact log_le_log hn (H.eqn.le.trans (mul_le_mul_of_nonneg_right H.high hq.le))
  have h₀ : (d:ℝ) ≤ n := by unfold n; push_cast; linarith
  have he : log m ≤ -(9/10)*log (q:ℝ) := by
    unfold m
    rw [log_mul hn.ne' (by positivity),log_mul (exp_pos _).ne' (exp_pos _).ne',log_exp,log_exp]
    linarith only [hl,hn',H.loggap111,H.loglo,H.row_lower111 hp hi,H.row_lower111 hs hj,
      mul_le_mul_of_nonneg_right h₀ hp,mul_le_mul_of_nonneg_right h₀ hs]
  have hu : m ≤ tol q/24 := by
    rw [←log_le_log_iff hm (by positivity),log_div ht.ne' (by norm_num),tol,log_rpow hq]
    linarith only [he,H.loglo,H.big,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 24)]
  have hf : m * fine112 q ℓ ≤ tol q/(16*q) := by
    rw [fine112,←log_le_log_iff (by positivity) (by positivity),
      log_mul hm.ne' (by positivity),log_div (by positivity) hq.ne',
      log_mul (by positivity : (10:ℝ)^5 ≠ 0) (by positivity),log_pow,log_pow,log_div ht.ne' (by positivity),
      log_mul (by norm_num) hq.ne',tol,log_rpow hq]
    push_cast
    linarith only [he,H.loglo,H.loggap111,H.big,
      log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16),
      log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]
  have hr : m * (q:ℝ)^(-(2/3):ℝ) ≤ tol q/(16*q) := by
    rw [←log_le_log_iff (by positivity) (by positivity),
      log_mul hm.ne' (by positivity),log_rpow hq,log_div ht.ne' (by positivity),
      log_mul (by norm_num) hq.ne',tol,log_rpow hq]
    linarith only [he,H.loglo,H.big,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16)]
  have hz : (q:ℝ)^(-(2/3):ℝ) ≤ 1/2 := by
    rw [←log_le_log_iff (by positivity) (by norm_num),log_rpow hq,
      log_div one_ne_zero (by norm_num),log_one]
    linarith only [H.loglo,H.big,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  refine ⟨hu,?_,by linarith only [hz,H.fine_bounds112.2]⟩
  rw [mul_add]
  exact (add_le_add hf hr).trans_eq (by ring)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.negative_cost113
