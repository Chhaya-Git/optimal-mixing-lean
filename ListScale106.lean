module
public import MarkBound106
public import GrowList102v103

@[expose] public section

/-! Use the same large-palette scale K for the test and the jump rate.
The bounds for deferred centre transfers still take ℓ = log d. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Operator49 Weights49
namespace HighListScale106
open Scale49 (Scale wide ratio)
variable {V C : Type*} [Fintype C] {G : Network V} {L : V → Finset C}
    {ℓ K κ : ℝ}

lemma log_bound (H : High105.Frame G L ℓ K) (htop : (Fintype.card C:ℝ) ≤ 2*exp ℓ) : Real.log (Fintype.card C) + 4 ≤ ℓ^4 := by
  have hb := HighBound106.log_bound H htop
  unfold Exponential50.fee at hb
  have hl : 1 ≤ ℓ := by linarith only [H.min]
  linarith only [hb,H.pos,mul_le_mul_of_nonneg_right H.min H.pos.le,
    pow_le_pow_right₀ hl (by decide : 2 ≤ 4)]

lemma of_frame (H : High105.Frame G L ℓ K) (htop : (Fintype.card C:ℝ) ≤ 2*exp ℓ) :
    Scale ℓ (Fintype.card C) (ℓ^4) (Real.sqrt (exp ℓ)) := by
  have h1 : 1 ≤ ℓ := by linarith [H.min]
  have hp := H.pos
  have hd := Real.sq_sqrt (exp_pos ℓ).le
  refine ⟨by linarith [H.min, le_self_pow₀ h1 (by decide : 4 ≠ 0)], wide H.min,
    by positivity, hd.symm, ratio H.min, (one_div_pos.mpr (Terminal48.b_pos hp)).le, ?_,
    log_bound H htop, add_nonneg (Real.log_nonneg (by exact_mod_cast H.hq)) (by norm_num)⟩
  rw [hd, Terminal48.b]
  field_simp
  have h2 : 2 ≤ ℓ^2 := by linarith [H.min, le_self_pow₀ h1 (by decide : 2 ≠ 0)]
  exact h2

open Budget49 (cap_le noise_le penalty_le)
theorem bound (H : High105.Frame G L ℓ K) (htop : (Fintype.card C:ℝ) ≤ 2*exp ℓ) (hκ : 1 ≤ κ) (hk : κ ≤ ℓ^4) :
    cap (Fintype.card C) ℓ ≤ 1 ∧ Graph49.loss κ ℓ ≤ 1/8 ∧
      Feasible49.bound (Fintype.card C) ℓ ≤ 4 * (exp ℓ)^2 := by
  have scale := of_frame H htop
  have hc := cap_le scale
  refine ⟨hc, ?_, ?_⟩
  · unfold Graph49.loss
    linarith only [noise_le scale,penalty_le scale hκ hk]
  · unfold Feasible49.bound
    have hd := (Resolve45.constants H.min).1
    nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg (exp ℓ))]

end HighListScale106
end


namespace HighListScale106
open scoped Classical
open PaperB Rates49 Redraw48 Graph49 Independent44
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
    {ℓ K : ℝ} {x y : V} {i : ↥(L x)}

theorem long (hk : 0 < K) (f : LState G L → ℝ) :
    energy K f ≤ shortMass K K f + 4 * diagonal K f := by
  simpa only [one_mul,mul_one] using Graph49.long hk (le_refl (1:ℝ)) f

theorem variance (hk : 0 < K) (F : Moves49.Env G L x i → ℝ) (y : V) :
    condVar (experiment (Moves49.mark G L x i) {y} (Cutoff45.lim K)) F ≤
      100 * Derivative49.site K F y := by
  simpa only [one_mul,mul_one] using Derivative49.variance hk (le_refl (1:ℝ)) F y

end HighListScale106
#print axioms HighListScale106.bound
#print axioms HighListScale106.long
#print axioms HighListScale106.variance
