module
public import JSUpperRange

@[expose] public section

/-! The deviation of a balanced table is between 0 and q-1.
Its entropy bonus controls the deviation in the lower half of this
interval and the deficit from q-1 in the upper half. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1600000

variable {d q : ℕ} {x : Fin q → Fin q → ℝ}
    {P : Cell q → (Fin d → Cell q) → ℝ}

theorem Balanced.dev_cap157 (H : Balanced x) : dev x ≤ (q:ℝ)-1 := by
  have hp : 0 < (q:ℝ) := by linarith only [size H]
  have he : (∑ i, ∑ j, x i j ^ 2) ≤ 1/(q:ℝ) * (∑ i, ∑ j, x i j) := by
    simp only [mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    have hb := single_le_sum (f:=x i) (fun k _ => H.nn i k) (mem_univ j)
    rw [H.row] at hb
    rw [sq]
    exact mul_le_mul_of_nonneg_right hb (H.nn i j)
  rw [total H,mul_one] at he
  rw [deviation H]
  refine sub_le_sub ?_ le_rfl
  exact (mul_le_mul_of_nonneg_left he (sq_nonneg (q:ℝ))).trans_eq (by field_simp)

def sharpCost157 (x : Fin q → Fin q → ℝ) : Prop :=
  ((q:ℝ)*log q/((q:ℝ)-1)-16/(q:ℝ)) * dev x +
    dev x * ((q:ℝ)-1-dev x)/(100*(q:ℝ)) ≤ (q:ℝ)*info x

theorem entropy_bonus157 {a b : ℝ} (hq : 2 < (q:ℝ)) (ha : 0 ≤ a)
    (hb : ((q:ℝ)-1)/2 ≤ b) : a/400 ≤ a*b/(100*(q:ℝ)) := by
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (show (q:ℝ)/4 ≤ b by linarith only [hq,hb]) ha]

theorem sharpCost157.small (hs : sharpCost157 x) (H : Balanced x)
    (hz : dev x ≤ ((q:ℝ)-1)/2) :
    ((q:ℝ)*log q/((q:ℝ)-1)-16/(q:ℝ)+1/400) * dev x ≤ (q:ℝ)*info x := by
  have hb := entropy_bonus157 (size H) (dev_nn x)
    (show ((q:ℝ)-1)/2 ≤ (q:ℝ)-1-dev x by linarith only [hz])
  unfold sharpCost157 at hs
  linarith only [hb,hs]

theorem sharpCost157.large (hs : sharpCost157 x) (H : Balanced x)
    (hz : ((q:ℝ)-1)/2 ≤ dev x) :
    (q:ℝ)*log q/((q:ℝ)-1) * dev x - 16 + ((q:ℝ)-1-dev x)/400 ≤ (q:ℝ)*info x := by
  have hp : 0 < (q:ℝ) := by linarith only [size H]
  have hb := entropy_bonus157 (size H) (sub_nonneg.mpr H.dev_cap157) hz
  rw [mul_comm ((q:ℝ)-1-dev x)] at hb
  have hc := mul_le_mul_of_nonneg_left (show dev x ≤ (q:ℝ) by linarith only [H.dev_cap157])
    (show 0 ≤ 16/(q:ℝ) by positivity)
  rw [div_mul_cancel₀ _ hp.ne'] at hc
  unfold sharpCost157 at hs
  linarith only [hb,hc,hs]

theorem tiny_power157 (hl : 10^36 ≤ log (d:ℝ)) (h : nearColourability d q) :
    (q:ℝ)^(-(1/10):ℝ) ≤ 1/1000 := by
  have H := coreWide hl h.1
  have hp := H.qp
  rw [←log_le_log_iff (by positivity) (by positivity),log_rpow hp,log_div one_ne_zero
    (by norm_num),log_one]
  linarith only [H.big,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1000)]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Balanced.dev_cap157
#print axioms PaperB.Overlap107.sharpCost157.small
#print axioms PaperB.Overlap107.sharpCost157.large
#print axioms PaperB.Overlap107.tiny_power157
