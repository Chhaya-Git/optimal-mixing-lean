module
public import EigenOperator116
public import Mathlib.Analysis.Normed.Algebra.Spectrum

@[expose] public section

/-! The spectral radius here is Mathlib's supremum over the entire
spectrum of the actual restricted linear operator. -/
noncomputable section
namespace PaperB.Overlap107
open Real Finset
open scoped ENNReal NNReal
set_option maxHeartbeats 1800000
variable {d q : ℕ} {ℓ r : ℝ}

theorem Scale.spectral_radius116 (H : Scale d q ℓ r) (hq : 2 ≤ q) :
    let ρ := spectralRadius ℂ (op116 hq (theta116 d (q-1)))
    ρ ≠ ⊤ ∧ (d:ℝ)*(|theta116 d (q-1)| + ρ.toReal^2) ≤ 124*ℓ^2/q ∧
      124*ℓ^2/q < 1/8 := by
  let B := 124*ℓ^2/(q:ℝ)/(d:ℝ) - |theta116 d (q-1)|
  let ρ := spectralRadius ℂ (op116 hq (theta116 d (q-1)))
  have hd : 0 < (d:ℝ) := by linarith only [H.dp,H.qp]
  have hb : 0 ≤ B := by
    unfold B
    rw [sub_nonneg,le_div_iff₀ hd,mul_comm]
    exact H.theta116_small.1.trans (div_le_div_of_nonneg_right
      (by linarith only [sq_nonneg ℓ]) H.qp.le)
  have hr : ρ ≤ ENNReal.ofReal (√B) := by
    unfold ρ
    rw [spectralRadius_eq_of_unital]
    refine iSup₂_le fun z hz => ?_
    have hs : ‖z‖^2 ≤ B := by
      unfold B
      rw [le_sub_iff_add_le,le_div_iff₀ hd]
      linarith only [(H.spectrum116 hz).1]
    have ht : ‖z‖ ≤ √B := Real.le_sqrt (norm_nonneg z) hb |>.mpr hs
    rw [←ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal ht
  have hr' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hr
  rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hr'
  have hs : ρ.toReal^2 ≤ B :=
    (pow_le_pow_left₀ ENNReal.toReal_nonneg hr' 2).trans_eq (Real.sq_sqrt hb)
  have he := (H.square116 (u:=0) (by simp)).2
  refine ⟨ne_of_lt (hr.trans_lt ENNReal.ofReal_lt_top),?_,he⟩
  unfold B at hs
  rw [le_sub_iff_add_le,le_div_iff₀ hd] at hs
  change (d:ℝ)*(|theta116 d (q-1)| + ρ.toReal^2) ≤ _
  linarith only [hs]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.spectral_radius116
