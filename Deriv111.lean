module
public import Mix111
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/-! Differentiate the joint cover polynomial directly. This product rule
applies at zero cell weights as well as in the interior of the simplex. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1500000

theorem marked_deriv111 {q d : ℕ} (E : (Fin d → Cell q) → Prop)
    (t : Cell q → ℝ) (u : ℝ) :
    HasDerivAt (fun v => chance E (mix111 t v)) (marked111 E t u) u := by
  unfold chance marked111
  apply HasDerivAt.fun_sum (A:=fun z v => wordWeight E (mix111 t v) z)
  intro z _
  by_cases h : E z
  · simp only [wordWeight,ite_eq_left h]
    have hd (i : Fin d) :
        HasDerivAt (fun v => mix111 t v (z i)) (change111 t (z i)) u := by
      simpa only [mix111,id_eq,one_mul] using
        (((hasDerivAt_id' u).mul_const (change111 t (z i))).const_add (product111 t (z i)))
    simpa only [smul_eq_mul,mul_comm] using
      (HasDerivAt.fun_finsetProd (u:=univ) (f:=fun i v => mix111 t v (z i))
        (f':=fun i => change111 t (z i)) (fun i _ => hd i))
  · simp only [wordWeight,ite_eq_right h]
    exact hasDerivAt_const u 0

end PaperB.Overlap107
#print axioms PaperB.Overlap107.marked_deriv111
