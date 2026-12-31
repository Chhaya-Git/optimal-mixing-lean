module
public import Omit109

@[expose] public section

/-! No additive loss in the weighted lower bound for the coupon sum. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {ℓ r : ℝ}

theorem Profile.collect109 (D : Profile x P) (H : Scale d q ℓ r)
    (hx : MassBound x) (hh : hbar x P ≤ 100*(defects x+1)/(q:ℝ)^2)
    (h : ∀ a ∈ sources108 x P, 0 < cell x a →
      999/1000*missing x + 1/2*clipped x r ≤
        Coupon x P a + omitCost x r a.1 + 40*d*hsrc x P a) :
    columnCost x r ≤ 998/1000*exp (-r)*couponMean x P + (d:ℝ)/2*hbar x P := by
  let K := 999/1000*missing x + 1/2*clipped x r
  have hb : 0 ≤ missing x := Nat.cast_nonneg _
  have ht := clip_nn D.bal (show 0 ≤ r by linarith only [H.low])
  have hK : 0 ≤ K := by unfold K; positivity
  have hp (a) (ha : a ∈ sources108 x P) :
      K*cell x a ≤ cell x a * Coupon x P a + cell x a * omitCost x r a.1 +
                     40*d*(cell x a * hsrc x P a) := by
    rcases ((cell_law D.bal).nn a).eq_or_lt with he|he
    · simp [←he]
    unfold K
    linarith only [mul_le_mul_of_nonneg_left (h a ha he) he.le]
  have hs := sum_le_sum hp
  rw [←mul_sum,sum_add_distrib,sum_add_distrib,←mul_sum] at hs
  have hu := (mul_le_mul_of_nonneg_left (D.heavy109 H hx hh) hK).trans hs
  have hz := mul_le_mul_of_nonneg_left (hsrc_sum D) (show (0:ℝ) ≤ 40*d by positivity)
  have hl : K*(999/1000) ≤ couponMean x P + 1/100*clipped x r + 40*d*hbar x P :=
    hu.trans (add_le_add (add_le_add le_rfl (omit_sum D H)) hz)
  have he := mul_le_mul_of_nonneg_left hl (exp_pos (-r)).le
  have hw := mul_le_mul_of_nonneg_right H.omit109.1
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) D.hbar_nonneg)
  unfold K at he
  unfold columnCost
  linarith only [he,hw,mul_nonneg (exp_pos (-r)).le hb,mul_nonneg (exp_pos (-r)).le ht,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) D.hbar_nonneg]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Profile.collect109

