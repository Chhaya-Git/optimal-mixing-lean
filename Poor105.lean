module
public import Mean105
public import BudgetF50

@[expose] public section

/-! The direct first moment counts colourings with many short lists.
It retains the actual mean q exp(-d/q), with tilt one. -/
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Real EnsembleY50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {n d q : ℕ} {ℓ : ℝ}

theorem mean_lower105 (H : RangeF50.Range n d q ℓ) :
    mean105 d q/2 ≤ MeanO50.mean d q := by
  have he : -((d:ℝ)/q) + -(1/1000) ≤ -(d:ℝ)/((q:ℝ)-1) := by
    rw [neg_div]
    linarith only [H.price]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) H.hq.le).trans
    (MeanO50.exponential H.many d))
  rw [exp_add,← mul_assoc,← mean105,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp (-(1/1000))])
    (by unfold mean105; positivity)

theorem rate105 (H : RangeF50.Range n d q ℓ) :
    mean105 d q/5 ≤ TailO50.rate d q (cutoff105 d q) 1 := by
  have hp : 0 ≤ mean105 d q := by unfold mean105; positivity
  have hcut : (cutoff105 d q:ℝ) ≤ mean105 d q/100 := Nat.floor_le (by positivity)
  have he : 1/2 ≤ 1-exp (-1) := by
    have h : exp (-1) ≤ 1/2 := by
      rw [exp_neg,← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith only [add_one_le_exp 1])
    linarith only [h]
  have h := mul_le_mul he (mean_lower105 H) (by positivity)
    (le_trans (by norm_num) he)
  unfold TailO50.rate
  linarith only [h,hp,hcut]

theorem poor_cost105 (H : RangeF50.Range n d q ℓ)
    (hM : ℓ^20 ≤ mean105 d q) :
    CostL50.cost n d q (cutoff105 d q) 1 (1/ℓ^16) ≤ -((n:ℝ)*ℓ/50) := by
  have hp := H.data.hℓ
  have h3 : 10 ≤ ℓ^3 := by
    linarith only [H.data.hl,le_self_pow₀ (show 1 ≤ ℓ by linarith only [H.data.hl])
      (by decide : 3 ≠ 0)]
  have hr : 2*ℓ ≤ 1/ℓ^16 * TailO50.rate d q (cutoff105 d q) 1 := by
    rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
    linarith only [rate105 H,hM,mul_le_mul_of_nonneg_right h3 (show 0 ≤ ℓ^17 by positivity)]
  have hm : log q + log 2 + 8 - (d:ℝ)/(2*q) -
      1/ℓ^16 * TailO50.rate d q (cutoff105 d q) 1 ≤ -(ℓ/50)-1 := by
    linarith only [BudgetF50.entropy H,hr,H.data.hl,
      log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),show 0 ≤ (d:ℝ)/(2*q) by positivity]
  unfold CostL50.cost
  linarith only [BudgetF50.hist H,mul_le_mul_of_nonneg_left hm H.data.hn.le]

theorem poor105 (H : RangeF50.Range (Fintype.card V) d q (log d))
    (hM : (log (d:ℝ))^20 ≤ mean105 d q) (hm : Even (Fintype.card V*d)) :
    uniform d (fun G : Network V => ¬BoundsE50.Poor G (Fin q) (1/(log d)^16)
      (cutoff105 d q)) ≤ exp (-((Fintype.card V:ℝ)*log d/50)) := by
  have hr : 0 ≤ TailO50.rate d (Fintype.card (Fin q)) (cutoff105 d q) 1 := by
    rw [Fintype.card_fin]
    exact le_trans (by unfold mean105; positivity) (rate105 H)
  refine (PoorL50.probability (C:=Fin q) H.data hm (by simpa using H.colors)
    zero_le_one hr _).trans ?_
  rw [Fintype.card_fin]
  exact exp_le_exp.mpr (poor_cost105 H hM)

end PaperB.Redraw93
#print axioms PaperB.Redraw93.mean_lower105
#print axioms PaperB.Redraw93.rate105
#print axioms PaperB.Redraw93.poor_cost105
#print axioms PaperB.Redraw93.poor105
