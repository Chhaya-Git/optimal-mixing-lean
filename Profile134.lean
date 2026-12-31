module
public import StrictCov134
public import Square134

@[expose] public section

/-! The exact limiting characteristic function after conditioning on
return. The resulting covariance may be singular. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Filter Matrix MeasureTheory
set_option maxHeartbeats 1700000

variable {C : Type} [Fintype C] {d : ℕ} {N : C → Finset C} {F : C → C → ℝ}
  {D M : ℝ} {μ : marked118 C d → ℝ}

def residual134 (N : C → Finset C) (M : ℝ) (μ : marked118 C d → ℝ) :=
  schur134 (cross134 μ (signed134 N) (signed134 N))
    (cross134 μ (signed134 N) (symmetricStep133 N M))
    (cross134 μ (symmetricStep133 N M) (symmetricStep133 N M))

theorem residual_pos134 (H : Model120 N F D M μ) (hd : damped119 N μ) :
    (residual134 N M μ).PosSemidef := by
  let A := cross134 μ (signed134 N) (signed134 N)
  let B := cross134 μ (signed134 N) (symmetricStep133 N M)
  let T := cross134 μ (symmetricStep133 N M) (symmetricStep133 N M)
  have hA : A.IsSymm := cross_symm134 _ _
  have hT : T.IsSymm := cross_symm134 _ _
  change (schur134 A B T).PosSemidef
  rw [Matrix.posSemidef_iff_dotProduct_mulVec,Matrix.isHermitian_iff_isSymm]
  constructor
  · rw [Matrix.IsSymm,schur134,transpose_sub,hT.eq,transpose_mul,transpose_mul,
      transpose_transpose,hA.inv.eq,Matrix.mul_assoc]
  intro t
  rw [star_trivial]
  let v := -(A⁻¹ *ᵥ (B *ᵥ t))
  have hn : 0 ≤ variance133 N M μ t v :=
    sum_nonneg fun p _ => mul_nonneg (H.law.nn p) (sq_nonneg _)
  rw [variance134,square134 A B T hA (signed_unit134 N H.law hd),
    show v + A⁻¹ *ᵥ (B *ᵥ t) = 0 from neg_add_cancel _,zero_dotProduct,zero_add] at hn
  exact hn

theorem profile_factor134 (H : Model120 N F D M μ) (hd : damped119 N μ)
    (t : reps118 N → ℝ) :
    profile133 N M μ t =
      Complex.exp (↑(-(t ⬝ᵥ (residual134 N M μ *ᵥ t))/2) : ℂ) * profile133 N M μ 0 := by
  unfold profile133 residual134
  simp_rw [variance134]
  rw [square_integral134 _ _ _ (cross_symm134 _ _) (signed_unit134 N H.law hd) t]
  simp only [mulVec_zero,dotProduct_zero,mul_zero,add_zero]

theorem ratio_char134 (H : Model120 N F D M μ) (hp : peaks118 N μ) (hd : damped119 N μ)
    (t : reps118 N → ℝ) :
    target133 N M μ t / (↑(target133 N M μ 0).re:ℂ) =
      Complex.exp (↑(-(t ⬝ᵥ (residual134 N M μ *ᵥ t))/2) : ℂ) := by
  have := evenSizes115.infinite d
  have hl := H.limit133 hp hd
  have he : target133 N M μ 0 = (↑(target133 N M μ 0).re:ℂ) := by
    refine tendsto_nhds_unique (hl 0) ?_
    refine ((Complex.continuous_ofReal.tendsto _).comp (mass_limit133 hl)).congr fun n => ?_
    exact (zero_char133 N M μ n).symm
  rw [div_eq_iff (Complex.ofReal_ne_zero.mpr (H.positive133 hp hd).ne'),←he,
    target133,target133,profile_factor134 H hd t]
  ring

end PaperB.Overlap107
#print axioms PaperB.Overlap107.residual_pos134
#print axioms PaperB.Overlap107.profile_factor134
#print axioms PaperB.Overlap107.ratio_char134
