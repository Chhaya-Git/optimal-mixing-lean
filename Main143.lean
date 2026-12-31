module
public import Colour143
public import Local143
public import Legal143
public import Test143

@[expose] public section

/-! Deterministic coefficient lower bounds from summing the colour tests at a fixed vertex. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Flags Flags.Secant
variable {V : Type} [Fintype V] {G : Network V} {q : ℕ} {K : ℝ}

theorem ls_lower143 (he : Nonempty (G.State (Fin q))) (v : V)
    (hk : 0 ≤ K) (h : logSob143 G q K) : log (q:ℝ) ≤ K := by
  let i := (Classical.choice he).val v
  have hp : 0 < q := Nat.zero_lt_of_lt i.isLt
  have hm : tot G.uniform (test143 v i) = 1/(q:ℝ) := marginal143 he v i
  have hl := local143 (G:=G) v (test143 v i)
    (fun s t hst => by simp only [test143,hst])
  rw [mass,square143,hm] at hl
  have hx := h (test143 v i)
  rw [square143,entropy143 v i hm] at hx
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 1/(q:ℝ))
  exact hx.trans ((mul_le_mul_of_nonneg_left hl hk).trans_eq (mul_comm _ _))

theorem et_lower143 (he : Nonempty (G.State (Fin q))) (v : V)
    (h : tensor143 G q K) : log (q:ℝ) ≤
      K * ∑ s : G.State (Fin q), G.uniform s * log ((G.legal v s).card:ℝ) := by
  have hp : 0 < q := Nat.zero_lt_of_lt ((Classical.choice he).val v).isLt
  have hx (i : Fin q) : (1/(q:ℝ))*log q ≤
      K * ∑ s : G.State (Fin q), G.uniform s * test143 v i s * log ((G.legal v s).card:ℝ) := by
    have hh := h (test143 v i) (fun s => by unfold test143; split <;> norm_num)
    rw [entropy143 v i (marginal143 he v i)] at hh
    exact hh.trans_eq (congrArg (fun z => K*z) (legal143 G v i))
  have hu := sum_le_sum (s:=univ) (fun i _ => hx i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc,
    mul_one_div_cancel (by positivity : (q:ℝ) ≠ 0),one_mul,←mul_sum,sum_comm] at hu
  simpa only [←sum_mul,←mul_sum,sum_test143,mul_one] using hu

end PaperB.Overlap107
#print axioms PaperB.Overlap107.ls_lower143
#print axioms PaperB.Overlap107.et_lower143
