module
public import Clean112
public import DropScale112

@[expose] public section

/-! In the reverse comparison the extra draw need not be exposed in the
witness calculation. Pay for it first using the single-drop estimate.
All remaining losses are events on words of just the shorter length. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1600000
variable {q d : ℕ} {t : Cell q → ℝ} {I J A B : Finset (Fin q)} {ℓ r : ℝ}

def dirty112 (I J A B : Finset (Fin q)) (z : Fin d → Cell q) :=
  cover111 I J z ∧ ¬ clean112 (I \ A) (J \ B) A B z

theorem clean_dirty112 (ht : Law t) (hz : 0 < blockMass111 t A B)
    (d : ℕ) (I J : Finset (Fin q)) :
    covChance111 t d I J ≤
      covChance111 (blockLaw111 t A B) d (I \ A) (J \ B) +
        chance (d:=d) (dirty112 I J A B) t := by
  refine le_trans ?_ (add_le_add (clean_le112 ht hz d (I \ A) (J \ B)) le_rfl)
  unfold covChance111 chance
  rw [←sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  have h : 0 ≤ ∏ k, t (z k) := prod_nonneg fun k _ => ht.nn _
  by_cases hc : clean112 (I \ A) (J \ B) A B z
  · by_cases he : cover111 I J z <;> simp [dirty112,wordWeight,hc,he,h]
  by_cases he : cover111 I J z <;> simp [dirty112,wordWeight,hc,he]

theorem Scale.clean_extra112 (S : Scale (d+1) q ℓ r) (ht : Law t)
    (hi : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hj : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q) :
    (1-384*ℓ/q)*covChance111 t (d+1) I J ≤ covChance111 t d I J := by
  have hdrop := S.drop112 ht (Nat.le_succ d) (by omega) hi hj
  have hx := hdrop.more ht (zero_le_one.trans S.k_ge112) 1
  rw [pow_one] at hx
  have hK : K112 q ℓ ≤ 2 := by
    rw [K112,show (2:ℝ) = 1+1 by norm_num]
    apply add_le_add le_rfl
    rw [div_le_iff₀ S.qp]
    linarith only [S.tiny112.2,mul_le_mul_of_nonneg_right S.tol_bounds.2.1 S.qp.le,
      S.lp,sq_nonneg (ℓ-1)]
  have h : (K112 q ℓ)^2 ≤ 1+384*ℓ/q := by
    have hx' := mul_nonneg (sub_nonneg.mpr hK) (sub_nonneg.mpr S.k_ge112)
    rw [show 384*ℓ/q = 3*(K112 q ℓ-1) by unfold K112;ring]
    linarith only [hx']
  have hp : 0 ≤ 384*ℓ/q := by
    have hℓ : 0 ≤ ℓ := by linarith only [S.lp]
    positivity
  linarith only [hx,mul_le_mul_of_nonneg_right h (cov_nn111 ht d I J),
    mul_le_mul_of_nonneg_left (cov_steps111 ht I J (Nat.le_succ d)) hp]

theorem Scale.clean_reverse112 (S : Scale (d+1) q ℓ r) (ht : Law t)
    (hi : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hj : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q)
    (hz : 0 < blockMass111 t A B) :
    (1-384*ℓ/q)*covChance111 t (d+1) I J ≤
      covChance111 (blockLaw111 t A B) d (I \ A) (J \ B) +
        chance (d:=d) (dirty112 I J A B) t :=
  (S.clean_extra112 ht hi hj).trans (clean_dirty112 ht hz d I J)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.clean_dirty112
#print axioms PaperB.Overlap107.Scale.clean_extra112
#print axioms PaperB.Overlap107.Scale.clean_reverse112
