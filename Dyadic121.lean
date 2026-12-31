module
public import Ball121

@[expose] public section

/-! A geometric majorant sums all shells above the fluctuation scale. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C V J : Type} [Fintype C] [Fintype V] [Fintype J]
  {N : C → Finset C} {F u x : C → C → ℝ} {d : ℕ}
  {M D R : ℝ} {μ : marked118 C d → ℝ}

def rho121 (M : ℝ) := exp (-(3*(M/20)))

theorem step121 {n : ℕ} (hM : 0 < M) (h : 1 ≤ (n:ℝ)*R^2) :
    decay120 n M (2*R) ≤ rho121 M * decay120 n M R := by
  unfold rho121 decay120
  rw [←exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right h hM.le]

theorem dyadic121
    (hm : Law μ) (hM : 0 < M) {K L : ℝ} (hK : 0 < K)
    (hb : ∀ R : ℝ, 0 < R → 2*R ≤ radius117 d M →
      shellMean120 V J N M R μ ≤ K * decay120 (Fintype.card V) M R)
    (hL : 2*L ≤ radius117 d M)
    (hR : 0 < R) (h : 1 ≤ (Fintype.card V:ℝ)*R^2)
    (k : ℕ) (hk : L ≤ 2^k*R) :
    ball121 V J N M L μ ≤ ball121 V J N M R μ +
      K/(1-rho121 M) * decay120 (Fintype.card V) M R := by
  have hh : 0 < 1-rho121 M := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith only [hM]))
  have hp := div_pos hK hh
  have ht (R : ℝ) : 0 < decay120 (Fintype.card V) M R := exp_pos _
  induction k generalizing R with
  | zero =>
    exact (ball_mono121 V J hm hM (by simpa using hk)).trans
      (le_add_of_nonneg_right (mul_pos hp (ht _)).le)
  | succ k ih =>
    by_cases he : L ≤ R
    · exact (ball_mono121 V J hm hM he).trans
        (le_add_of_nonneg_right (mul_pos hp (ht _)).le)
    have hh' : 1 ≤ (Fintype.card V:ℝ)*(2*R)^2 := by linarith only [h]
    rw [pow_succ,mul_assoc] at hk
    have h1 := ih (by positivity) hh' hk
    rw [double121 V J N M μ hR.le] at h1
    have ha := hb R hR (by linarith only [he,hL])
    have hc := mul_le_mul_of_nonneg_left (step121 hM h) hp.le
    refine h1.trans ((add_le_add (add_le_add le_rfl ha) hc).trans_eq ?_)
    field_simp
    ring

end PaperB.Overlap107
#print axioms PaperB.Overlap107.step121
#print axioms PaperB.Overlap107.dyadic121
