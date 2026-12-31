module
public import Exp134
public import Elliptic134
public import Integral134
public import Prefactor134

@[expose] public section

/-! The covariance after weighting is strictly inside the domain of the Gaussian integral. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C V J : Type} [Fintype C] [Fintype V] [Fintype J]
  {d : ℕ} {N : C → Finset C} {F : C → C → ℝ} {D M : ℝ}
  {μ : marked118 C d → ℝ}
open MeasureTheory Filter
variable {ν : ProbabilityMeasure (space134 N)}

open Matrix

def residualDet134 {B : Type} [Fintype B] [DecidableEq B] (G : Matrix B B ℝ) :=
  (1 - (1/2:ℝ) • G).det

theorem eval_weight134 {B : Type} [Fintype B] [DecidableEq B] {G : Matrix B B ℝ}
    (hG : G.PosSemidef) (hp : 0 < expMean134 G) :
    (1 - (1/2:ℝ) • G).PosDef ∧ (expMean134 G)^2 * residualDet134 G = 1 := by
  have hsym : G.IsSymm := Matrix.isHermitian_iff_isSymm.mp hG.isHermitian
  have ha : (1 - (1/2:ℝ) • G).IsSymm := by
    rw [Matrix.IsSymm,transpose_sub,transpose_one,transpose_smul,hsym.eq]
  rw [exp_mean134 hG] at hp ⊢
  have hb := elliptic134 _ ha (pos_of_mul_pos_right hp (by positivity))
  refine ⟨hb,?_⟩
  have hc := hb.det_pos
  rw [integral134 _ hb,inv_pow,←mul_div_assoc,inv_mul_cancel₀ (by positivity),
    div_pow,one_pow,sq_sqrt hc.le,residualDet134,div_mul_cancel₀ _ hc.ne']

theorem Model120.exp_pos134 (H : Model120 N F D M μ) (hp : peaks118 N μ)
    (hd : damped119 N μ) : 0 < expMean134 (residual134 N M μ) :=
  pos_of_mul_pos_right (H.constant_pos134 hp hd) (H.positive133 hp hd).le

theorem Model120.det134 (H : Model120 N F D M μ) (hp : peaks118 N μ)
    (hd : damped119 N μ) :
    (constant134 N M μ)^2 * (signedCov134 N μ).det *
      residualDet134 (residual134 N M μ) = 2 * ((d:ℝ)/M)^Fintype.card (reps118 N) := by
  have hg := (eval_weight134 (residual_pos134 H hd) (H.exp_pos134 hp hd)).2
  rw [constant134,mul_pow,mul_right_comm _ _ (signedCov134 N μ).det,
    H.square_mass134 hd,mul_assoc,hg,mul_one]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.eval_weight134
#print axioms PaperB.Overlap107.Model120.exp_pos134
#print axioms PaperB.Overlap107.Model120.det134
