module
public import RegularScale109

@[expose] public section

noncomputable section
namespace PaperB.Overlap107
open Real
variable {d q : ℕ} {ℓ r : ℝ}

theorem Scale.micro109 (H : Scale d q ℓ r) : ℓ^2*sourceTheta q ≤ 1/10^12 := by
  have hp := H.qp
  have hℓ : 0 < ℓ := by linarith only [H.big]
  have hlog := log_le_sub_one_of_pos (show 0 < ℓ/1000 by positivity)
  rw [log_div hℓ.ne' (by norm_num)] at hlog
  unfold sourceTheta
  rw [← log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_rpow hp,
    log_div (by norm_num) (by norm_num),log_one,log_pow]
  push_cast
  linarith only [H.loglo,H.big,hlog,log_le_sub_one_of_pos (show (0:ℝ) < 1000 by norm_num),
    log_le_sub_one_of_pos (show (0:ℝ) < 10 by norm_num)]
end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.micro109

