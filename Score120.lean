module
public import TiltProduct120
public import Expectations117
public import Decorate117
public import Distance117
public import JointPort115

@[expose] public section

/-! The log change of measure for a configuration depends on its
directed edge frequencies. At zero total test weight the constant
reference frequency can be subtracted in each allowed entry. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1500000

variable {C V : Type} [Fintype C] [Fintype V] [Nonempty V]
  {N : C → Finset C} {d : ℕ} {M : ℝ} {u : C → C → ℝ}

theorem ports_shift120 (f : V → marked118 C d) (M : ℝ) (a b : C) :
    shift117 M (centre115 f) (words115 f) a b = emp115 (ports115 f) (a,b) - 1/M := by
  rw [ports_eq115,shift117]

theorem score_total120 (hd : 0 < d) (f : V → marked118 C d)
    (hv : ∀ v i, (f v).2 i ∈ N (f v).1) (hu : (∑ i, rowMass117 N u i) = 0) :
    (∑ v, score117 d M u (f v)) = (Fintype.card V:ℝ) *
      ((d:ℝ)*M*inner117 N u (shift117 M (centre115 f) (words115 f))) := by
  have hoff := off117 hd (centre_law115 f) (words_law115 f)
    (fun a _ z hz => words_support115 f (E:=fun b w => ∀ i, w i ∈ N b) hv a z hz)
  have he : emp115 f = fun p => centre115 f p.1 * words115 f p.1 p.2 :=
    funext fun p => joint_eq115 f p.1 p.2
  rw [empirical_avg115 f (score117 d M u),he]
  exact congrArg ((Fintype.card V:ℝ) * ·) (score_mean117 M hd hoff hu)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.ports_shift120
#print axioms PaperB.Overlap107.score_total120
