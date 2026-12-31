module
public import Average131

@[expose] public section

/-! A position reads its incoming port backwards and the outgoing one forwards. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {K : Type} [Fintype K] {d q : ℕ}

def reads131 (w : marked118 (Fin q) d) (u : Bool ↪ Fin d) (a b : Cell q) : Prop :=
  (w.2 (u false),w.1) = a ∧ (w.1,w.2 (u true)) = b

def kernel131 (Z : OneData114 d q) (a b : Cell q) :=
  ∑ u : Bool ↪ Fin d, ∑ w : marked118 (Fin q) d,
    if reads131 w u a b then Z.1 w.1 * Z.2 w.1 w.2 else 0

def polynomial131 (ρ : Equiv.Perm K) (Z : OneData114 d q) :=
  ∑ z : K → Cell q, ∏ i, kernel131 Z (z i) (z (ρ i))

theorem kernel_cont131 (a b : Cell q) : Continuous (fun Z : OneData114 d q => kernel131 Z a b) := by
  unfold kernel131
  refine continuous_finsetSum _ fun u _ => continuous_finsetSum _ fun w _ => ?_
  by_cases hr : reads131 w u a b
  · simp only [ite_eq_left hr]
    fun_prop
  simp only [ite_eq_right hr]
  exact continuous_const

theorem polynomial_cont131 (ρ : Equiv.Perm K) :
    Continuous (fun Z : OneData114 d q => polynomial131 ρ Z) := by
  unfold polynomial131
  exact continuous_finsetSum _ fun _ _ =>
    continuous_finsetProd _ fun _ _ => kernel_cont131 _ _

end PaperB.Overlap107
#print axioms PaperB.Overlap107.kernel_cont131
#print axioms PaperB.Overlap107.polynomial_cont131
