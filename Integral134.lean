module
public import Square134
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

/-! Gaussian normalization on functions on a finite type, with product
Lebesgue measure. The substitution uses a real Gram factor of the
positive definite matrix and the absolute value of its determinant. -/
noncomputable section
namespace PaperB.Overlap107
open Real Matrix MeasureTheory
open scoped MatrixOrder
set_option maxHeartbeats 2000000

theorem standard_integral134 (B : Type) [Fintype B] :
    (∫ v : B → ℝ, Real.exp (-(v ⬝ᵥ v)/2)) = (Real.sqrt (2*Real.pi))^Fintype.card B := by
  have h (v : B → ℝ) :
      Real.exp (-(v ⬝ᵥ v)/2) = ∏ b, Real.exp (-(1/2:ℝ)*(v b)^2) := by
    rw [←Real.exp_sum,←Finset.mul_sum]
    simp only [sq, dotProduct]
    congr 1
    ring
  simp_rw [h]
  rw [integral_fintype_prod_volume_eq_prod (fun _ : B => fun x : ℝ =>
    Real.exp (-(1/2:ℝ)*x^2))]
  simp only [integral_gaussian,Finset.prod_const,Finset.card_univ]
  rw [show Real.pi/(1/2) = 2*Real.pi by ring]

variable {B : Type} [Fintype B] [DecidableEq B]

theorem substitute134 (L : Matrix B B ℝ) (hn : L.det ≠ 0) (f : (B → ℝ) → ℝ)
    (hf : Continuous f) :
    (∫ x : B → ℝ, f (L *ᵥ x)) = (∫ y : B → ℝ, f y) / |L.det| := by
  have hc : Continuous (Matrix.toLin' L) := LinearMap.continuous_on_pi _
  change (∫ x : B → ℝ, f (Matrix.toLin' L x)) = _
  rw [←integral_map hc.aemeasurable hf.aestronglyMeasurable,
    Real.map_matrix_volume_pi_eq_smul_volume_pi hn,integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _),smul_eq_mul,abs_inv,div_eq_mul_inv,mul_comm]

theorem integral134 (A : Matrix B B ℝ) (hA : A.PosDef) :
    (∫ v : B → ℝ, Real.exp (-(v ⬝ᵥ (A *ᵥ v))/2)) =
      (Real.sqrt (2*Real.pi))^Fintype.card B / Real.sqrt A.det := by
  obtain ⟨L,hL⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.posSemidef.nonneg
  rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] at hL
  have he : A.det = L.det ^ 2 := by rw [hL,Matrix.det_mul,Matrix.det_transpose,sq]
  have hn : L.det ≠ 0 := by
    intro hz
    have hp := hA.det_pos
    rw [he,hz] at hp
    norm_num at hp
  have hc : Continuous (fun v : B → ℝ => Real.exp (-(v ⬝ᵥ v)/2)) := by
    unfold dotProduct
    fun_prop
  have hq (v : B → ℝ) : v ⬝ᵥ (A *ᵥ v) = (L *ᵥ v) ⬝ᵥ (L *ᵥ v) := by
    rw [hL,←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose]
  simp_rw [hq]
  rw [he,Real.sqrt_sq_eq_abs,←standard_integral134]
  exact substitute134 L hn _ hc

theorem complex_integral134 (A : Matrix B B ℝ) (hA : A.PosDef) :
    (∫ v : B → ℝ, Complex.exp (↑(-(v ⬝ᵥ (A *ᵥ v))/2) : ℂ)) =
      (↑((Real.sqrt (2*Real.pi))^Fintype.card B / Real.sqrt A.det) : ℂ) := by
  simp only [←Complex.ofReal_exp,integral_complex_ofReal,integral134 A hA]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.complex_integral134
#print axioms PaperB.Overlap107.standard_integral134
#print axioms PaperB.Overlap107.substitute134
#print axioms PaperB.Overlap107.integral134
