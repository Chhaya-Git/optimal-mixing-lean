module
public import Resolvent135
public import Series135
public import Jacobi135

@[expose] public section

/-! The log determinant identity on a closed real interval via Jacobi and the mean value theorem. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Matrix Filter
variable {B : Type} [Fintype B] [DecidableEq B] {A : Matrix B B ℝ}


theorem logdet135 (h : decays135 A) :
    exp (primitive135 (coefficients135 A) 1) * (1-A).det = 1 := by
  let g := primitive135 (coefficients135 A)
  let f (s : ℝ) := exp (g s) * (1 - s • A).det
  have hc : ContinuousOn f (Set.Icc (0:ℝ) 1) := by
    have he : Continuous (fun s : ℝ => 1 - s • A) := by fun_prop
    exact (primitive_cont135 _ (summable_trace135 h)).rexp.mul he.matrix_det.continuousOn
  have hx (s : ℝ) (hs : s ∈ Set.Ioo (0:ℝ) 1) : HasDerivAt f 0 s := by
    have hs' := Set.Ioo_subset_Icc_self hs
    have ht := primitive_deriv135 _ (summable_trace135 h) hs
    rw [(trace_series135 h hs').tsum_eq] at ht
    have hj := jacobi135 A _ s (inverse135 (scale_decay135 h hs'))
    have hd := ht.exp.mul hj
    convert hd using 1
    ring
  obtain ⟨s,_,he⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) zero_lt_one hc hx
  have hz : g 0 = 0 := by simp [g,primitive135]
  have hv : f 0 = 1 := by simp [f,hz]
  rw [hv,sub_zero,div_one] at he
  have hu := sub_eq_zero.mp he.symm
  simpa only [f,g,one_smul] using hu

end PaperB.Overlap107
#print axioms PaperB.Overlap107.logdet135
