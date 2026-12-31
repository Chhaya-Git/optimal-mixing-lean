module
public import Mean105
public import RangeF50

@[expose] public section

noncomputable section
namespace PaperB.Redraw93
open Real
variable {n d q : ℕ} {κ : ℝ}

/-- Below half load the expected available list dominates any power up to 20. -/
theorem large105 (H : RangeF50.Range n d q (log d))
    (h : (d:ℝ)/q ≤ log d/2) : (log (d:ℝ))^20 ≤ mean105 d q := by
  have hl := H.data.hℓ
  have hs : (log (d:ℝ))^21 ≤ exp (log d/2) := by
    rw [← log_le_log_iff (by positivity) (exp_pos _),log_pow,log_exp]
    push_cast
    linarith only [H.log.1,H.log.2]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg h)) H.hq.le)
  rw [exp_neg,←div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  apply le_of_mul_le_mul_left _ hl
  refine le_trans ?_ H.order
  calc
    _ = (log (d:ℝ))^21 * exp (log d/2) := by ring
    _ ≤ exp (log d/2) * exp (log d/2) := mul_le_mul_of_nonneg_right hs (exp_pos _).le
    _ = d := by rw [←exp_add,add_halves,H.data.log]

theorem cutoff105_le (d q : ℕ) : cutoff105 d q ≤ q := by
  have hp : 0 ≤ (d:ℝ)/q := by positivity
  have hu : mean105 d q ≤ q :=
    mul_le_of_le_one_right (Nat.cast_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr hp))
  have hz : 0 ≤ mean105 d q := by unfold mean105; positivity
  exact Nat.cast_le (α:=ℝ) |>.mp ((Nat.floor_le (by positivity : 0 ≤ mean105 d q/100)).trans
    (by linarith only [hu,hz]))

theorem le_cutoff105 (H : RangeF50.Range n d q (log d))
    (hm : (log (d:ℝ))^20 ≤ mean105 d q) (hk : κ ≤ (log (d:ℝ))^4) :
    ⌈κ*log d⌉₊ ≤ cutoff105 d q := by
  have hl := H.data.hℓ
  have h₁ : 1 ≤ log (d:ℝ) := by linarith only [H.data.hl]
  have h₂ := pow_le_pow_right₀ h₁ (by decide : 6 ≤ 20)
  have h₃ := mul_le_mul_of_nonneg_right H.data.hl (show 0 ≤ (log (d:ℝ))^5 by positivity)
  have h₄ := one_le_pow₀ h₁ (n:=5)
  apply le_trans (Nat.ceil_mono (mul_le_mul_of_nonneg_right hk hl.le))
  apply Nat.le_floor
  have hc := Nat.ceil_lt_add_one (show 0 ≤ (log (d:ℝ))^4*log d by positivity)
  linarith only [hm,h₂,h₃,h₄,hc]

theorem cutoff_bounds105 (H : RangeF50.Range n d q (log d))
    (hm : (log (d:ℝ))^20 ≤ mean105 d q) :
    ⌈10000*log (d:ℝ)⌉₊ ≤ cutoff105 d q ∧ cutoff105 d q ≤ q := by
  refine ⟨le_cutoff105 H hm ?_,cutoff105_le _ _⟩
  exact le_trans (by linarith only [H.data.min] : 10000 ≤ log (d:ℝ))
    (le_self_pow₀ (by linarith only [H.data.hl]) (by decide))

end PaperB.Redraw93
#print axioms PaperB.Redraw93.large105
#print axioms PaperB.Redraw93.cutoff105_le
#print axioms PaperB.Redraw93.le_cutoff105
#print axioms PaperB.Redraw93.cutoff_bounds105
