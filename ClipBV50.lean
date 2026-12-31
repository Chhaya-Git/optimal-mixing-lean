module
public import Net50Replay

@[expose] public section

/-! A quadratic charge with linear growth above the low-coordinate cutoff. -/
noncomputable section
open scoped Classical
open Finset Real PaperB TiltBO50 DrawO50 SlotsBF50 EnsembleY50 RangeF50
namespace ClipBV50
set_option maxHeartbeats 1800000
variable {V I : Type*} [Fintype V] [Fintype I] {G : Network V}
    {f g : V → ℝ} {p a b : I → ℝ} {X Y S T : Finset V}
    {n d m k q : ℕ} {ℓ r D A B L z : ℝ} {x w t σ : ℝ} {i j : ℤ}

def clip (L x : ℝ) := min (x^2) (4*L*|x|)

lemma cross (hw : |w| ≤ L) (x : ℝ) :
    2*|w| * |x| ≤ 3/5*clip L x + 5/3*w^2 := by
  rw [clip,mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 3/5),← min_add_add_right]
  refine le_min ?_ ?_
  · linarith only [sq_nonneg (5*|w|-3*|x|),sq_abs w,sq_abs x]
  linarith only [mul_le_mul_of_nonneg_right hw (abs_nonneg x),
    mul_nonneg (abs_nonneg w) (abs_nonneg x),sq_nonneg w]

lemma lower (hx : |x| ≤ 1/100) : 1 + x + (49/100)*x^2 ≤ exp x := by
  have h := (abs_le.mp (Real.exp_bound (hx.trans (by norm_num : (1:ℝ)/100 ≤ 1))
    (by decide : 0 < 3))).1
  norm_num [sum_range_succ,Nat.factorial] at h
  linarith only [h,sq_nonneg x,show |x|^3 ≤ 1/100*x^2 by
    rw [pow_succ,sq_abs,mul_comm]
    exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)]

lemma tiny (hx : |x| ≤ 1/100) (hy : w ≤ x^2) :
    exp w ≤ 1 + 21/20*(exp x + exp (-x) - 2) := by
  have h₁ : x^2 ≤ 1/10000 := by
    linarith only [pow_le_pow_left₀ (abs_nonneg _) hx 2,sq_abs x]
  have h₂ := PairBS50.sharp (x:=x^2) (by rw [abs_of_nonneg (sq_nonneg _)];linarith)
  refine (exp_le_exp.mpr hy).trans ?_
  linarith only [h₂,lower hx,lower (x:=-x) (by rwa [abs_neg]),sq_nonneg x,
    mul_le_mul_of_nonneg_right h₁ (sq_nonneg x)]

lemma large (hx : 1/100 ≤ x) (hy : w ≤ 1/1000*x) :
    exp w ≤ 1 + 21/20*(exp x + exp (-x) - 2) := by
  have hc := convexOn_exp.2 (Set.mem_univ x) (Set.mem_univ 0)
    (by norm_num : (0:ℝ) ≤ 1/1000) (by norm_num : (0:ℝ) ≤ 999/1000) (by norm_num)
  rw [smul_eq_mul,smul_eq_mul,mul_zero,add_zero,smul_eq_mul,smul_eq_mul,exp_zero] at hc
  have ht : exp x - 1 ≤ 101*(exp x + exp (-x) - 2) := by
    have he := add_one_le_exp x
    have hu := mul_nonneg (show 0 ≤ exp x - 1 by linarith)
      (show 0 ≤ 100*exp x-101 by linarith)
    have hs := mul_nonneg (exp_pos (-x)).le hu
    rw [← mul_assoc, mul_sub (exp (-x)),← exp_add,neg_add_cancel,exp_zero,mul_one] at hs
    linarith only [hs,show exp (-x)*exp x = 1 by rw [← exp_add,neg_add_cancel,exp_zero]]
  linarith only [ht,hc,exp_le_exp.mpr hy,hx,add_one_le_exp x]

theorem twist (ht : 0 ≤ t) (hL : 4*t*L ≤ 1/1000) (x : ℝ) :
    exp (t^2*clip L x) ≤ 1 + 21/20*(exp (t*x) + exp (-(t*x)) - 2) := by
  rcases le_total |t*x| (1/100) with h|h
  · exact tiny h (by rw [mul_pow];exact mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg _))
  have he : t^2*clip L x ≤ 1/1000*|t*x| := by
    rw [abs_mul,abs_of_nonneg ht]
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg t)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ t*|x|)]
  have hu := large h he
  rcases le_or_gt 0 (t*x) with hp|hp
  · rwa [abs_of_nonneg hp] at hu
  rw [abs_of_neg hp,neg_neg,add_comm (exp _)] at hu
  exact hu

end ClipBV50
#print axioms ClipBV50.twist
