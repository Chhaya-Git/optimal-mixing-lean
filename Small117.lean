module
public import Localize117
public import PairGap115

@[expose] public section

/-! After normalization the expected number outside the window is smaller than any fixed inverse power, uniformly in the identification of ports. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter
variable {d q : ℕ}

theorem window_small117 (a d k : ℕ) {M η : ℝ} (hp : 0 < M) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ R : ℝ,
      (n:ℝ)^k * exp (-(n:ℝ)*R) *
        (penalty115 a d n * exp ((n:ℝ)*(R-M/10*(window117 n)^2))) < η := by
  have ht := window_decay117 (k+a*a^d) (a*a) d
    (show 0 < M/10 by positivity)
  filter_upwards [ht.eventually (gt_mem_nhds hη)] with n hn
  intro R
  have hm : (n:ℝ)^k * penalty115 a d n ≤ loss115 (k+a*a^d) (a*a) d n := by
    unfold penalty115 loss115
    rw [pow_add,mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by linarith) k) (by positivity)
  rw [mul_mul_mul_comm,←exp_add,show -(n:ℝ)*R+(n:ℝ)*(R-M/10*(window117 n)^2) =
    -(n:ℝ)*(M/10*(window117 n)^2) by ring]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hm (exp_pos _).le) hn

end PaperB.Overlap107
#print axioms PaperB.Overlap107.window_small117
