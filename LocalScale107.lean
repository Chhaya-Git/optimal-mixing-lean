module
public import Localise107

@[expose] public section

/-! A sufficient explicit smallness condition for the localisation bound. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1400000
variable {q : ℕ} {x : Fin q → Fin q → ℝ} {ℓ C : ℝ}

theorem local_small (H : Balanced x) (hl : 10^36 ≤ ℓ) (hC : C ≤ ℓ)
    (hq : ℓ/2 ≤ log (q:ℝ)) :
    C * ℓ^2 * (q:ℝ)^(-(1/8):ℝ) * q ≤ (q:ℝ)^(9/10:ℝ) := by
  have hp : 0 < (q:ℝ) := by linarith only [size H]
  have hℓ : 0 < ℓ := by linarith only [hl]
  have hlog : log ℓ ≤ ℓ/1000 := by
    have h₁ := log_le_sub_one_of_pos (show 0 < ℓ/2000 by positivity)
    rw [log_div hℓ.ne' (by norm_num)] at h₁
    linarith only [h₁,hl,log_le_sub_one_of_pos (show (0:ℝ) < 2000 by norm_num)]
  have hpow : ℓ^3 ≤ (q:ℝ)^(1/40:ℝ) := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_rpow hp]
    norm_num
    linarith only [hq,hlog,hℓ]
  have hs : C * ℓ^2 ≤ (q:ℝ)^(1/40:ℝ) := by
    linarith only [hpow,mul_le_mul_of_nonneg_right hC (sq_nonneg ℓ)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs
    (by positivity : 0 ≤ (q:ℝ)^(-(1/8):ℝ))) hp.le).trans_eq ?_
  rw [← rpow_add hp,← rpow_add_one hp.ne']
  norm_num

theorem localise_explicit (H : Balanced x) (hl : 10^36 ≤ ℓ) (hC : C ≤ ℓ)
    (hq : ℓ/2 ≤ log (q:ℝ)) (hs : 0 < dev x)
    (hcost : ℓ*((∑ i ∈ (J x)ᶜ, rowS x i)+(∑ i ∈ J x, (1-R x i i))) +
      (tinyCount x:ℝ)/q ≤ C*ℓ^2*(q:ℝ)^(-(1/8):ℝ) * dev x) :
    ((J x)ᶜ.card:ℝ)+(∑ i ∈ J x,(1-R x i i)) ≤ (q:ℝ)^(9/10:ℝ) :=
  localise H (by linarith only [hl]) hs hcost (local_small H hl hC hq)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.local_small
#print axioms PaperB.Overlap107.localise_explicit
