module
public import Iterate112

@[expose] public section

/-! In the transition band deleting at most eight good lines removes
at most 24/q of the mass. An extra 128ℓ draws cover the resulting loss. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1500000
variable {q d n N : ℕ} {t : Cell q → ℝ} {A B : Finset (Fin q)}
variable {ℓ r m : ℝ}

namespace Scale
variable (S : Scale n q ℓ r)
include S

theorem required_mass112 (p : Fin q → ℝ) (hA : ∀ i ∈ A, |((q:ℝ)-1)*p i-1| ≤ tol q) :
    ∑ i ∈ A, p i ≤ A.card * (3/(q:ℝ)) := by
  have hp := S.qp
  have h₂ : (3:ℝ) ≤ q := by linarith only [S.many]
  have hv := S.tol_bounds.2.1
  have h (i : Fin q) (hi : i ∈ A) : p i ≤ 3/(q:ℝ) := by
    apply le_of_mul_le_mul_left _ (show 0 < (q:ℝ)-1 by linarith only [h₂])
    rw [←mul_div_assoc,le_div_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (hA i hi)).2 hp.le,
      mul_le_mul_of_nonneg_left hv hp.le,h₂]
  exact (sum_le_sum (s:=A) (g:=fun _ => 3/(q:ℝ)) h).trans_eq
    (by rw [sum_const,nsmul_eq_mul])

theorem block_loss112 (ht : Law t) (hcount : A.card+B.card ≤ 8)
    (hA : ∀ i ∈ A, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hB : ∀ j ∈ B, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q) :
    1-blockMass111 t A B ≤ 24/(q:ℝ) := by
  have hw : (A.card:ℝ)+B.card ≤ 8 := by exact_mod_cast hcount
  have hp := S.required_mass112 _ hA
  have hp' := S.required_mass112 _ hB
  have hn : 0 ≤ ∑ i ∈ A, ∑ j ∈ B, t (i,j) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => ht.nn _
  unfold blockMass111
  linarith only [hp,hp',hn,mul_le_mul_of_nonneg_right hw
    (by positivity : 0 ≤ 3/(q:ℝ)),show 24/(q:ℝ) = 8*(3/q) by ring]

theorem delete_failure112 (hd : d ≤ n) (hN : 128*ℓ ≤ N)
    (hloss : 1-m ≤ 24/(q:ℝ)) :
    0 < m ∧ exp ((d:ℝ)*(1-m)-N*(m/2)) ≤ tol q/16 := by
  have hp := S.qp
  have hm : 3/4 ≤ m := by
    have h : 24/(q:ℝ) ≤ 1/4 := (div_le_iff₀ hp).mpr (by linarith only [S.many])
    linarith only [hloss,h]
  have hd' : (d:ℝ) ≤ ℓ*q := (Nat.cast_le.mpr hd).trans (S.eqn.le.trans
    (mul_le_mul_of_nonneg_right S.high hp.le))
  have hdq : (d:ℝ)*(24/q) ≤ 24*ℓ := by
    rw [←mul_div_assoc,div_le_iff₀ hp]
    linarith only [hd']
  have h : (d:ℝ)*(1-m)-N*(m/2) ≤ -24*ℓ := by
    linarith only [hdq,mul_le_mul_of_nonneg_left hloss (Nat.cast_nonneg (α:=ℝ) d),
      mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℝ) N),hN]
  refine ⟨by linarith only [hm],(exp_le_exp.mpr h).trans ?_⟩
  apply le_trans _ (div_le_div_of_nonneg_right S.tol_bounds.2.2.2 (by norm_num : (0:ℝ) ≤ 16))
  rw [←le_log_iff_exp_le (by positivity),log_div (by positivity) (by norm_num),
    log_div one_ne_zero hp.ne',log_one]
  linarith only [S.loghi,S.big,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16)]

theorem delete_slack112 {a b e : ℝ} (hb : 0 ≤ b) (he : e ≤ tol q/16)
    (h : (1-e)*a ≤ (1+tol q/4)*b) : a ≤ (1+tol q/2)*b := by
  obtain ⟨hτ,hτ',_⟩ := S.tol_bounds
  have hp : 0 < 1-e := by linarith only [he,hτ']
  have hroom : 1+tol q/4 ≤ (1-e)*(1+tol q/2) := by
    linarith only [he,mul_le_mul_of_nonneg_right he hτ.le,
      mul_le_mul_of_nonneg_right hτ' hτ.le,hτ]
  apply le_of_mul_le_mul_left _ hp
  rw [←mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_right hroom hb)

end Scale
end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.required_mass112
#print axioms PaperB.Overlap107.Scale.block_loss112
#print axioms PaperB.Overlap107.Scale.delete_failure112
#print axioms PaperB.Overlap107.Scale.delete_slack112
