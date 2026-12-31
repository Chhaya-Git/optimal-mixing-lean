module
public import RegimeF50

@[expose] public section

/-! Use the probability floor exp of minus d log two minus log q and check the relation between the block and entropy scales. -/
noncomputable section
open scoped Classical
open Finset Real PaperB TailO50 MeanO50 CostL50 ScopeH50
namespace ScaleF50
set_option maxHeartbeats 1600000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I]
  {i j : C} {d n k q m : ℕ} {ℓ β p r s : ℝ}
open RegimeF50
variable {K : ℝ} {J : ℕ}

def base (d q : ℕ) := d*log 2+log q

variable (H : Regime n d q m J ℓ K)
include H

lemma large : 1 ≤ log q := by
  have hp := H.min
  exact (le_log_iff_exp_le H.range.hq).mpr (by linarith [exp_one_lt_d9,H.range.large])

lemma nonnegative : 0 ≤ base d q :=
  add_nonneg (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num)))
    (le_trans zero_le_one (large H))

lemma floor : exp (-base d q) ≤ (1/2)^d/(q:ℝ) := by
  rw [base,neg_add,exp_add,exp_neg,exp_neg,exp_nat_mul,
    exp_log (by norm_num : (0:ℝ) < 2),exp_log H.range.hq,one_div,inv_pow,div_eq_mul_inv]

lemma high : base d q ≤ 2*d := by
  have hp := H.range.hq
  have hd := H.range.data.hd
  have he : 1 ≤ (d:ℝ)/q := by linarith [H.lower,H.min]
  have hu : (q:ℝ) ≤ d := by simpa using (le_div_iff₀ hp).mp he
  unfold base
  linarith only [mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)) hd.le,log_le_sub_one_of_pos hp,hu]

lemma scale (hj : 0 < J) :
    J=1 ∨ base d q*(2*m*J) ≤ n*log q := by
  by_cases h : J=1
  · exact Or.inl h
  right
  have hu : 2*m*J ≤ 4*m*(J-1) := by
    rw [mul_comm 2,mul_comm 4,mul_assoc,mul_assoc]
    exact Nat.mul_le_mul_left m (by omega)
  have he := (Nat.cast_le (α:=ℝ)).mpr hu |>.trans H.budget
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at he
  have hp := H.range.data.hℓ
  have hd := H.range.data.hd
  have hn := H.range.data.hn
  refine le_trans (mul_le_mul (high H) he (by positivity) (by positivity)) ?_
  refine le_trans ?_ (le_mul_of_one_le_right hn.le (large H))
  unfold DensityM50.fraction
  field_simp
  linarith [le_self_pow₀ (by linarith [H.min] : 1 ≤ ℓ) (by decide : 13 ≠ 0),H.min]

end ScaleF50
#print axioms ScaleF50.floor
#print axioms ScaleF50.scale
