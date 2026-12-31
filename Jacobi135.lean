module
public import Main134
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/-! Jacobi's identity on the line I − tA. In the permutation expansion
at I a derivative can remove only one factor, whereas every nonidentity
permutation has at least two vanishing factors. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Matrix Finset
set_option maxHeartbeats 1800000
variable {B : Type} [Fintype B] [DecidableEq B]

theorem det_identity135 (Y : Matrix B B ℝ) :
    HasDerivAt (fun t : ℝ => (1 + t • Y).det) Y.trace 0 := by
  have hσ (σ : Equiv.Perm B) : HasDerivAt
      (fun t : ℝ => (↑(Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, (1 + t • Y) (σ i) i)
      (if σ = 1 then Y.trace else 0) 0 := by
    have h (i : B) : HasDerivAt (fun t : ℝ => (1 + t • Y) (σ i) i) (Y (σ i) i) 0 := by
      simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
      exact (hasDerivAt_mul_const _).const_add _
    have h' := (HasDerivAt.fun_finsetProd (u := univ) (fun i _ => h i)).const_mul
      (↑(Equiv.Perm.sign σ : ℤ) : ℝ)
    simp only [zero_smul,add_zero,smul_eq_mul] at h'
    by_cases he : σ = 1
    · subst σ
      simpa [Matrix.trace, Equiv.Perm.one_apply, Matrix.one_apply] using h'
    have hz (i : B) : (∏ j ∈ univ.erase i, (1 : Matrix B B ℝ) (σ j) j) = 0 := by
      obtain ⟨k,hk⟩ := not_forall.mp (mt Equiv.ext he)
      change σ k ≠ k at hk
      by_cases hi : k = i
      · subst k
        exact prod_eq_zero (mem_erase.mpr ⟨hk,mem_univ _⟩)
          (Matrix.one_apply_ne (fun hfix => hk (σ.injective hfix)))
      exact prod_eq_zero (mem_erase.mpr ⟨hi,mem_univ _⟩) (Matrix.one_apply_ne hk)
    simpa only [ite_eq_right he,hz,zero_mul,sum_const_zero,mul_zero] using h'
  simpa only [Matrix.det_apply',sum_ite_eq',mem_univ,ite_true] using
    (HasDerivAt.fun_sum (u := univ) (fun σ _ => hσ σ))

theorem jacobi135 (A X : Matrix B B ℝ) (s : ℝ) (h : (1 - s • A) * X = 1) :
    HasDerivAt (fun t : ℝ => (1 - t • A).det) (- (1 - s • A).det * (X * A).trace) s := by
  have h₀ : HasDerivAt (fun t : ℝ => (1 + t • (X*A)).det) (X*A).trace (s-s) :=
    sub_self s ▸ det_identity135 (X*A)
  have he (t : ℝ) : (1 - t • A).det = (1 - s • A).det * (1 + (s-t) • (X*A)).det := by
    rw [← Matrix.det_mul,Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,← Matrix.mul_assoc,
      h,Matrix.one_mul,sub_smul]
    congr 1
    abel
  rw [funext he]
  rw [neg_mul,←mul_neg]
  exact (h₀.comp_const_sub s s).const_mul _

end PaperB.Overlap107
#print axioms PaperB.Overlap107.det_identity135
#print axioms PaperB.Overlap107.jacobi135
