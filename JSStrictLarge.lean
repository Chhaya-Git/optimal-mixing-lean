module
public import JSStrictEndpoint
public import JSRate

@[expose] public section

/-! No simultaneous-covering estimate is required for large overlap.
The exact logarithm of the edge term and the table entropy suffice. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1600000

variable {d q : ℕ} {x : Fin q → Fin q → ℝ}
    {P : Cell q → (Fin d → Cell q) → ℝ}

theorem Profile.drop_cover157 (D : Profile x P) :
    correction x P - (d:ℝ)/2*hbar x P ≤ -2*log (Draw84.p d (q-1)) := by
  have hs : ∑ a, cell x a * log (pairHit x P a) ≤ 0 := by
    refine sum_nonpos fun a _ => ?_
    rcases ((cell_law D.bal).nn a).eq_or_lt with ha|ha
    · rw [←ha,zero_mul]
    have ht := tilt_law (freq_law (D.law a ha) D.len) (D.positive_ref ha)
    have hu : pairHit x P a ≤ 1 := chance_le ht (valid a)
    exact mul_nonpos_of_nonneg_of_nonpos ha.le (log_nonpos (D.hit_pos a ha).le hu)
  rw [D.correction_eq]
  linarith only [hs,mul_nonneg (show 0 ≤ (d:ℝ)/2 by positivity) D.hbar_nonneg]

theorem Profile.large_decay157 (D : Profile x P) (hl : 10^36 ≤ log (d:ℝ))
    (h : nearColourability d q) (he : sharpCost157 x) (hz : ((q:ℝ)-1)/2 ≤ dev x) :
    (q:ℝ) * (phi x P - 2*Draw84.rate d q) ≤ 23 - (q:ℝ)*allRate148 d q := by
  have hq := Nat.cast_nonneg (α:=ℝ) q
  have ht := endpoint_tangent157 hl h (dev_nn x) D.bal.dev_cap157
  have hu := mul_le_mul_of_nonneg_left D.drop_cover157 hq
  have hv := mul_le_mul_of_nonneg_left D.rate hq
  linarith only [ht,hu,hv,coupon157 hl h,he.large D.bal hz]

theorem Profile.strict_large157 (D : Profile x P) (hl : 10^36 ≤ log (d:ℝ))
    (h : nearColourability d q) (hu : 32 < (q:ℝ)*allRate148 d q)
    (he : sharpCost157 x) (hz : ((q:ℝ)-1)/2 ≤ dev x) :
    phi x P < 2*Draw84.rate d q := by
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α:=ℝ) q)
  linarith only [D.large_decay157 hl h he hz,hu]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Profile.drop_cover157
#print axioms PaperB.Overlap107.Profile.large_decay157
#print axioms PaperB.Overlap107.Profile.strict_large157
