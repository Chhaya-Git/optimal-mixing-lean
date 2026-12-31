module
public import Profile92

@[expose] public section

namespace PaperB.Tables92
open Real

private lemma log_four93 : log 4 = 2*log 2 := by
  rw [show (4:ℝ) = 2*2 by norm_num, log_mul (by norm_num) (by norm_num), two_mul]

/-- At the upper edge of the band there is still at least this much
expected missing-colour mass on the degree scale. -/
theorem density93 {ℓ r : ℝ} (hl : 0 < ℓ) (hb : r ≤ ℓ-2*log ℓ+log 2+1/10) :
    ℓ^2/4 ≤ exp ℓ*exp (-r) := by
  have h := log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
  rw [log_inv] at h
  rw [← exp_add, ← log_le_log_iff (by positivity) (exp_pos _), log_exp,
    log_div (by positivity) (by norm_num), log_pow, log_four93]
  norm_num
  linarith only [hb,h]

theorem band93 {ℓ r : ℝ} (hl : 100 ≤ log ℓ) (hp : 0 < ℓ)
    (hb : |r-(ℓ-2*log ℓ+log 2)| ≤ 1/10) : 1 ≤ r ∧ r ≤ ℓ := by
  have h₂ := log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  have ht := log_le_sub_one_of_pos (show 0 < ℓ/4 by positivity)
  rw [log_div hp.ne' (by norm_num), log_four93] at ht
  obtain ⟨h₁,h₃⟩ := abs_le.mp hb
  constructor <;> linarith only [hl,h₁,h₂,h₃,ht]

end PaperB.Tables92

#print axioms PaperB.Tables92.density93
#print axioms PaperB.Tables92.band93
