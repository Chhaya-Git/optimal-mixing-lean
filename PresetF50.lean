module
public import FractionF50

@[expose] public section

/-! Choose the empirical constants once and recover the numerical restrictions from the coverage threshold. -/
noncomputable section
open scoped Classical
open Finset Real PaperB TailO50 MeanO50 CostL50 ScopeH50
namespace PresetF50
set_option maxHeartbeats 1600000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I]
  {i j : C} {d n k q m : ℕ} {ℓ β p r s : ℝ}
open AtomBudget50

def B := ConstantsK50.B (1/400) 2000
def P := cap (6*B+1)
def R := cap P
def T (K : ℝ) := ChooseH50.cap K R

lemma positive : 0 < B := by unfold B ConstantsK50.B; positivity

lemma grow {x : ℝ} (h : 0 ≤ x) : 1+x ≤ cap x := by
  unfold cap
  linarith [add_one_le_exp (4*x)]

lemma hp : 1+6*B ≤ P := by
  have ht := positive
  exact le_trans (by linarith) (grow (show 0 ≤ 6*B+1 by positivity))

lemma hp' : 1 ≤ P := by linarith [hp,positive]
lemma hr : 1+P ≤ R := grow (by linarith [hp'])
lemma hr' : 1 ≤ R := by linarith [hp',hr]

variable {K : ℝ} (hk : 1 ≤ K) (hc : T K ≤ ℓ)
include hk hc

lemma exponent : exp (32768*R) ≤ ℓ := by
  refine le_trans ?_ hc
  have hu : 32768*R ≤ 6*ChooseH50.gap K R+3 := by
    linarith [ChooseH50.high (R:=R) hk,hr']
  exact (exp_le_exp.mpr hu).trans
    (le_mul_of_one_le_left (exp_pos _).le (by linarith : 1 ≤ 40960*K))

lemma first : 32*1024*R ≤ log ℓ :=
  (le_log_iff_exp_le ((exp_pos _).trans_le (exponent hk hc))).mpr (by
    convert exponent hk hc using 2; ring)

lemma large : B ≤ log ℓ := by linarith [first hk hc,hp,hr,positive]

lemma square : 2*3200000*1024*(cap R)^2 ≤ ℓ := by
  have ht : 2*3200000*1024*(32:ℝ)^2 ≤ exp 50 := by
    have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (by linarith [add_one_le_exp 1] : 2 ≤ exp 1) 50
    rw [← exp_nat_mul] at he
    norm_num at he
    linarith
  unfold cap
  rw [mul_pow,← mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_right ht (sq_nonneg _)) ?_
  rw [pow_two,← exp_add,← exp_add]
  exact (exp_le_exp.mpr (by linarith [hr'] : 50+(4*R+4*R) ≤ 32768*R)).trans (exponent hk hc)

lemma linear : 2*cap R ≤ ℓ := by
  have hu : 1 ≤ cap R := by linarith [grow (by linarith [hr'] : 0 ≤ R),hr']
  nlinarith [square hk hc]

end PresetF50
#print axioms PresetF50.first
#print axioms PresetF50.square
