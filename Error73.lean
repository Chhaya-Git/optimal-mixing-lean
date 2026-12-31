module
public import Risk73
public import Bounds73

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Error73
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open ScopeH50 PaperB.Network
variable {n d : ℕ} {ℓ x : ℝ}


namespace Price
variable (h : Data n d ℓ)
include h

lemma controlled : scale_error n d ℓ ≤ 10^30*(d:ℝ)^10/n := by
  have hu : WeightedBP50.error n d ℓ ≤ 2*(d:ℝ)^3/n+d^3/(n:ℝ) := by
    unfold WeightedBP50.error PayBP50.floor
    rw [div_mul_eq_mul_div]
    exact add_le_add (le_refl _) (byRow h)
  have hl := h.hℓ
  have hd := h.hd
  have hn := h.hn
  have hb := byFrac h (x:=50) (by norm_num) (by norm_num)
  have hc := byFrac h (x:=200) (by norm_num) (by norm_num)
  unfold scale_error mean_error target_error few_error path_error spatial_error
    fraction_error graph_error ProbabilityBA50.error
  have he : 1/(n:ℝ) + 4*(d^3/(n:ℝ)) + 2*(d:ℝ)^2/n +
      (SizeG50.cost n d 8 2+SizeG50.cost n d 2 1/((n:ℝ)/2048)) +
      d^3/(n:ℝ) + (2*(d:ℝ)^3/n + d^3/(n:ℝ)) + (2*(d:ℝ)^3/n+d^3/(n:ℝ)) +
      2*d/(n:ℝ) + 100*(d:ℝ)^3/n +
      (SizeG50.cost n d 8 2+SizeG50.cost n d 2 1/((n:ℝ)/exp ℓ)) +
      2*(d^3/(n:ℝ)) + (2*(d:ℝ)^3/n+d^3/(n:ℝ)) ≤ 10^30*(d:ℝ)^10/n := by
    unfold SizeG50.cost EdgesG50.scale
    rw [h.log]
    norm_num
    field_simp
    linarith only [one_le_pow₀ (n:=10) (hp h),
      pow_le_pow_right₀ (hp h) (by decide : 1 ≤ 10),
      pow_le_pow_right₀ (hp h) (by decide : 2 ≤ 10),
      pow_le_pow_right₀ (hp h) (by decide : 3 ≤ 10),
      pow_le_pow_right₀ (hp h) (by decide : 4 ≤ 10)]
  linarith only [he,hu,hb,hc,inv h,bySize h,short h,byRow h,few h,target h]
#print axioms controlled
end Price

end Error73
