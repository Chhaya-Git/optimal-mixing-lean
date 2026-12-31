module
public import IterateScale112

@[expose] public section

/-! Retain the log-squared over q comparison for the light cells. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {N n : ℕ} {ℓ r m K : ℝ} {t : Cell q → ℝ} {I J A B : Finset (Fin q)}
theorem Drop112.more_cost112 {ε : ℝ} (H : Drop112 d t I J K) (ht : Law t) (hk : 1 ≤ K)
    (hbudget : (K^2)^N * K^8 ≤ 1 + ε)
    {A B : Finset (Fin q)} (hcount : A.card+B.card ≤ 8) :
    covChance111 t (d+N) (I \ A) (J \ B) ≤
      (1+ε)*covChance111 t d I J := by
  have hp := zero_le_one.trans hk
  have hx : (K^2)^N * K^(A.card+B.card) ≤ 1+ε :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk hcount) (by positivity)).trans hbudget
  refine ((H.sub sdiff_subset sdiff_subset).more ht hp N).trans ?_
  refine (mul_le_mul_of_nonneg_left (H.drop_many ht hk A B) (by positivity)).trans ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right hx (cov_nn111 ht _ _ _)


def fine112 (q : ℕ) (ℓ : ℝ) := 10^5 * ℓ^2/(q:ℝ)

namespace Scale
variable (S : Scale n q ℓ r)
include S

theorem delete_precise112 (hd : d ≤ n) (hN : 128*ℓ ≤ N)
    (hloss : 1-m ≤ 24/(q:ℝ)) :
    0 < m ∧ exp ((d:ℝ)*(1-m)-N*(m/2)) ≤ 1/(q:ℝ) := by
  have hp := S.qp
  have hm : 3/4 ≤ m := by
    have h : 24/(q:ℝ) ≤ 1/4 := (div_le_iff₀ hp).mpr (by linarith only [S.many])
    linarith only [hloss,h]
  have hd' : (d:ℝ) ≤ ℓ*q := (Nat.cast_le.mpr hd).trans (S.eqn.le.trans
    (mul_le_mul_of_nonneg_right S.high hp.le))
  have hdq : (d:ℝ)*(24/q) ≤ 24*ℓ := by
    rw [←mul_div_assoc,div_le_iff₀ hp]
    linarith only [hd']
  have h : (d:ℝ)*(1-m)-N*(m/2) ≤ -24*ℓ := by
    linarith only [hdq,mul_le_mul_of_nonneg_left hloss (Nat.cast_nonneg (α:=ℝ) d),
      mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℝ) N),hN]
  refine ⟨by linarith only [hm],(exp_le_exp.mpr h).trans ?_⟩
  rw [←le_log_iff_exp_le (by positivity),log_div one_ne_zero hp.ne',log_one]
  linarith only [S.loghi,S.big]

theorem fine_bounds112 : 2/(q:ℝ) ≤ fine112 q ℓ ∧ fine112 q ℓ ≤ 1/2 := by
  have hq := S.qp
  unfold fine112
  constructor
  · exact div_le_div_of_nonneg_right (by nlinarith only [S.lp]) hq.le
  rw [div_le_iff₀ hq]
  linarith only [S.tiny112.2,mul_le_mul_of_nonneg_right S.tol_bounds.2.1 hq.le,sq_nonneg ℓ]

theorem refine_cost112 {a b e : ℝ} (hb : 0 ≤ b) (he : e ≤ 1/(q:ℝ))
    (h : (1-e)*a ≤ (1+fine112 q ℓ)*b) : a ≤ (1+2*fine112 q ℓ)*b := by
  obtain ⟨hf,hu⟩ := S.fine_bounds112
  rw [show (2:ℝ)/q = 2*(1/q) by ring] at hf
  have hf' : 0 ≤ fine112 q ℓ := by unfold fine112; positivity
  have hp : 0 < 1-e := by linarith only [he,hf,hu]
  have hroom : 1+fine112 q ℓ ≤ (1-e)*(1+2*fine112 q ℓ) := by
    linarith only [he,hf,mul_le_mul_of_nonneg_right he hf',
      mul_le_mul_of_nonneg_left hu (show 0 ≤ 1/(q:ℝ) by positivity)]
  apply le_of_mul_le_mul_left _ hp
  rw [←mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_right hroom hb)

end Scale
end PaperB.Overlap107
#print axioms PaperB.Overlap107.Drop112.more_cost112
#print axioms PaperB.Overlap107.Scale.delete_precise112
#print axioms PaperB.Overlap107.Scale.refine_cost112
