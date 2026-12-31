module
public import FixedK50

@[expose] public section

/-! Use a geometric sequence of truncation levels. The extra
factor 2^j pays for both the smaller threshold and the smaller set
of allowed exceptions. -/
noncomputable section
open scoped Classical
open Finset Real PaperB ScalesD50
namespace TruncateK50
set_option maxHeartbeats 1700000
variable {n q m M k₀ k N j : ℕ} {ℓ p₀ s c d x t z u A R H : ℝ}

open ConstantsK50 InputsK50
open Frame45 (ratio)
variable (D : Off n q M k₀ p₀ ℓ s c)
include D

def trunc (s c : ℝ) (j : ℕ) := base s c + 12*log (r j)

omit D in
lemma pos (s c : ℝ) (j : ℕ) : 0 ≤ trunc s c j := by
  unfold trunc base
  linarith [Lpos s c,Real.log_nonneg (one j)]

omit D in
lemma weight (s c : ℝ) (j : ℕ) : exp (trunc s c j) = 16*B s c*(r j)^12 := by
  have hr : 0 < r j := by linarith [one j]
  rw [trunc,exp_add,show (12:ℝ) = (12:ℕ) by norm_num,exp_nat_mul,exp_log hr,B]
  ring

omit D in
lemma side (s c : ℝ) (j : ℕ) :
    56 * exp (2+2*L s c+(1/16)*trunc s c j) ≤ B s c*r j := by
  have hr : 0 < r j := by linarith [one j]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (ConstantsK50.grid s c) hr.le)
  rw [mul_assoc]
  have h : 2+2*L s c+(1/16)*trunc s c j ≤
      2+2*L s c+base s c/16 + log (r j) := by
    unfold trunc
    linarith [Real.log_nonneg (one j)]
  have he := exp_le_exp.mpr h
  rw [exp_add _ (log _),exp_log hr] at he
  exact mul_le_mul_of_nonneg_left he (by norm_num)

lemma target (h : price (B s c/ℓ) j < 1) :
    8*(2/price (B s c/ℓ) j + 5)*exp (2+2*L s c+(1/16)*trunc s c j) ≤ ℓ := by
  have hp := (Lpos s c).trans_le (L_le s c)
  have hr : 0 < r j := by linarith [one j]
  have hl := D.positive
  have hp' : 0 < price (B s c/ℓ) j := by unfold price; positivity
  apply le_of_mul_le_mul_right _ hp'
  have he : ℓ*price (B s c/ℓ) j = B s c*r j := by unfold price; field_simp
  rw [he]
  have hx : (2/price (B s c/ℓ) j + 5)*price (B s c/ℓ) j ≤ 7 := by
    rw [add_mul,div_mul_cancel₀ _ hp'.ne']
    linarith
  linarith only [side s c j,mul_le_mul_of_nonneg_right hx
    (exp_pos (2+2*L s c+(1/16)*trunc s c j)).le]

lemma margin (j : ℕ) :
    32*ℓ ≤ exp (trunc s c j)*(1/(r j)^10)*(2/price (B s c/ℓ) j+5) := by
  have hp := (Lpos s c).trans_le (L_le s c)
  have hr : 0 < r j := by linarith [one j]
  have hl := D.positive
  rw [weight]
  calc
    _ ≤ 32*ℓ*r j := le_mul_of_one_le_right (by positivity) (one j)
    _ = 16*B s c*(r j)^12*(1/(r j)^10)*(2/price (B s c/ℓ) j) := by
      unfold price
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by norm_num)) (by positivity)

end TruncateK50
#print axioms TruncateK50.target
#print axioms TruncateK50.margin
