module
public import Length72

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Explicit72
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open ScopeH50 Stable65 Mean69 Scale71
variable {n d ℓ A r v ε L T b X : ℝ}


open PresetF50 RegimeF50
variable {N Q D m J : ℕ} {K : ℝ}

lemma one (h : Data N D ℓ) (hh : (D:ℝ)^6 ≤ N) :
    ((20 * √(D:ℝ)/(10000*ℓ)+1/10^10)/Allowance50.cutoff N D ℓ)*steps N D ℓ ≤ 1 := by
  have hd := h.hd
  have hl := h.hℓ
  have hn := h.hn
  have hp : 1 ≤ (D:ℝ) := by linarith only [h.hl,h.high]
  have hu : 20 * √(D:ℝ)/(10000*ℓ)+1/10^10 ≤ D := by
    have hs : √(D:ℝ) ≤ D := (sqrt_le_iff.mpr ⟨hd.le,le_self_pow₀ hp (by decide)⟩)
    have he : 20 * √(D:ℝ)/(10000*ℓ) ≤ (D:ℝ)/2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [hs,mul_le_mul_of_nonneg_left h.hl hd.le,hd]
    linarith only [he,hp]
  refine le_trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hu (by unfold Allowance50.cutoff; positivity))
      (Nat.cast_nonneg (α:=ℝ) (steps N D ℓ))) ?_
  unfold Allowance50.cutoff
  field_simp
  linarith only [(steps_bound h hh).2]

lemma coef_bound (h : Regime N D Q m J ℓ K) :
    coef N Q D ℓ (steps N D ℓ) ≤ 10^12*(D:ℝ)^3*ℓ^14 := by
  have g := h.range.data
  have hd := g.hd
  have hl := g.hℓ
  have hn := g.hn
  have hp := h.range.hq
  have hj : 0 < (steps N D ℓ:ℝ) := by unfold steps;positivity
  have he : (Q:ℝ) ≤ D := by
    have ht := (le_div_iff₀ hp).mp h.lower
    linarith only [ht,hp,mul_le_mul_of_nonneg_right g.hl hp.le]
  have hr : Real.log Q ≤ ℓ := (Real.log_le_iff_le_exp hp).mpr (by rw [h.degree];exact he)
  have hs : (N:ℝ)*Real.log Q/(steps N D ℓ:ℝ) ≤ 16*(D:ℝ)^3*ℓ^14 := by
    rw [div_le_iff₀ hj]
    linarith only [mul_le_mul_of_nonneg_left hr hn.le,
      mul_le_mul_of_nonneg_right (steps_bound g h.size).1 hl.le]
  have ho := one g h.size
  have ht : 1 ≤ (D:ℝ)^3*ℓ^14 := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith only [g.high,g.hl])) (one_le_pow₀ (by linarith only [g.hl]))
  have hlog : 0 ≤ Real.log Q := Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ Q from h.colors))
  unfold coef
  rw [div_le_iff₀ (by norm_num)]
  linarith only [hs,ht,mul_le_mul_of_nonneg_left ho
    (show 0 ≤ (N:ℝ)*Real.log Q/(steps N D ℓ:ℝ)+2 by positivity)]
#print axioms coef_bound

end Explicit72
