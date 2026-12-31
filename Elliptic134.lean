module
public import Square134
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-! Positive finite mass of a Gaussian kernel forces strict positivity
of its quadratic form. A direction of nonpositive curvature would allow
two arbitrarily distant translates of the kernel to dominate it. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Filter Matrix MeasureTheory
set_option maxHeartbeats 1800000

variable {B : Type} [Fintype B]

private theorem tail134 (f : (B → ℝ) → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hp : 0 < ∫ x, f x)
    (hs : ∀ n : ℕ, ∃ u : B → ℝ, 2*(n:ℝ) ≤ ‖u‖ ∧
      ∀ x, f x ≤ f (x+u) + f (x+ -u)) : False := by
  have hi : Integrable f := by
    by_contra h
    exact hp.ne' (integral_undef h)
  let T (n : ℕ) := {x : B → ℝ | (n:ℝ) ≤ ‖x‖}
  let g (n : ℕ) := (T n).indicator f
  have hgi (n : ℕ) : Integrable (g n) :=
    hi.indicator (isClosed_le continuous_const continuous_norm).measurableSet
  have hgn (n : ℕ) (x : B → ℝ) : 0 ≤ g n x := by
    by_cases h : x ∈ T n <;> simp [g,h,hf]
  have ht : Tendsto (fun n => ∫ x, g n x) atTop (nhds (∫ _x : B → ℝ, (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (F := g) (f := fun _ => 0) f
      (fun n => (hgi n).aestronglyMeasurable) hi ?_ ?_
    · intro n
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs,abs_of_nonneg (hgn n x)]
      by_cases h : x ∈ T n <;> simp [g,h,hf]
    · refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ‖x‖)] with n hn
      exact (Set.indicator_of_notMem (show x ∉ T n from not_le.mpr hn) f).symm
  rw [integral_zero] at ht
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (show 0 < (∫ x, f x)/4 by positivity))).exists
  obtain ⟨u,hu,hsu⟩ := hs n
  have hpt (x : B → ℝ) : f x ≤ g n x + (g n (x+u) + g n (x+ -u)) := by
    by_cases hx : x ∈ T n
    · rw [show g n x = f x from Set.indicator_of_mem hx f]
      exact le_add_of_nonneg_right (add_nonneg (hgn _ _) (hgn _ _))
    have hx' : ‖x‖ < (n:ℝ) := lt_of_not_ge hx
    have htail (w : B → ℝ) (hw : ‖w‖ = ‖u‖) : g n (x+w) = f (x+w) := by
      refine Set.indicator_of_mem (show x+w ∈ T n from ?_) f
      change (n:ℝ) ≤ ‖x+w‖
      have ha := norm_sub_le (x+w) x
      rw [add_sub_cancel_left] at ha
      linarith
    rw [htail u rfl,htail (-u) (norm_neg _)]
    exact le_add_of_nonneg_of_le (hgn n x) (hsu x)
  have i₁ := (hgi n).comp_add_right u
  have i₂ := (hgi n).comp_add_right (-u)
  have h := integral_mono hi ((hgi n).add (i₁.add i₂)) hpt
  rw [integral_add' (hgi n) (i₁.add i₂), integral_add' i₁ i₂,
    integral_add_right_eq_self,integral_add_right_eq_self] at h
  change (∫ x, g n x) < (∫ x, f x)/4 at hn
  linarith

theorem elliptic134 (A : Matrix B B ℝ) (hA : A.IsSymm)
    (hp : 0 < ∫ v : B → ℝ, Real.exp (-(v ⬝ᵥ (A *ᵥ v))/2)) : A.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec,Matrix.isHermitian_iff_isSymm]
  refine ⟨hA,?_⟩
  intro v hv
  rw [star_trivial]
  by_contra! h
  refine tail134 (fun x => exp (-(x ⬝ᵥ (A *ᵥ x))/2)) (fun x => (exp_pos _).le) hp ?_
  intro n
  let r := 2*(n:ℝ)/‖v‖
  have hr : 0 ≤ r := by unfold r; positivity
  let u := r • v
  have hu : ‖u‖ = 2*(n:ℝ) := by
    rw [show u = r • v from rfl,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]
    exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)
  have hu' : u ⬝ᵥ (A *ᵥ u) ≤ 0 := by
    unfold u
    rw [mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hr (mul_nonpos_of_nonneg_of_nonpos hr h)
  refine ⟨u,hu.ge,?_⟩
  intro x
  have he : (x+u) ⬝ᵥ (A *ᵥ (x+u)) + (x+ -u) ⬝ᵥ (A *ᵥ (x+ -u)) =
      2 * (x ⬝ᵥ (A *ᵥ x) + u ⬝ᵥ (A *ᵥ u)) := by
    simp only [mulVec_add,mulVec_neg,add_dotProduct,dotProduct_add,neg_dotProduct,dotProduct_neg]
    ring
  by_cases hx : (x+u) ⬝ᵥ (A *ᵥ (x+u)) ≤ x ⬝ᵥ (A *ᵥ x)
  · exact le_add_of_le_of_nonneg (exp_le_exp.mpr (by linarith)) (exp_pos _).le
  · exact le_add_of_nonneg_of_le (exp_pos _).le (exp_le_exp.mpr (by linarith))

end PaperB.Overlap107
#print axioms PaperB.Overlap107.elliptic134
