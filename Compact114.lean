module
public import Types114

@[expose] public section

/-! Compact feasible domain for conditional laws, with arbitrary bounded
entries allowed on unused sources. All constraints are polynomial. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}


abbrev Data114 (d q : ℕ) :=
  (Fin q → Fin q → ℝ) × (Cell q → (Fin d → Cell q) → ℝ)

def feasible114 (d q : ℕ) : Set (Data114 d q) :=
  Set.Icc 0 1 ∩ {Z |
    (∑ a, cell Z.1 a) = 1 ∧
    (∀ a, cell Z.1 a * ∑ z, Z.2 a z = cell Z.1 a) ∧
    (∀ a z, ¬ valid a z → cell Z.1 a * Z.2 a z = 0) ∧
    ∀ a b, cell Z.1 a * freq (Z.2 a) b = cell Z.1 b * freq (Z.2 b) a}

theorem freq_cont114 (a b : Cell q) :
    Continuous fun Z : Data114 d q => freq (Z.2 a) b := by
  unfold freq
  refine Continuous.div_const (continuous_finsetSum _ fun z _ =>
    continuous_finsetSum _ fun i _ => ?_) _
  by_cases h : z i = b
  · simp only [ite_eq_left h]
    fun_prop
  · simp only [ite_eq_right h]
    exact continuous_const

theorem feasible_compact114 : IsCompact (feasible114 d q) := by
  apply isCompact_Icc.inter_right
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter (isClosed_eq ?_ continuous_const)
    (IsClosed.inter (isClosed_iInter fun a => isClosed_eq ?_ ?_)
      (IsClosed.inter (isClosed_iInter fun a => isClosed_iInter fun z =>
        isClosed_iInter fun _ => isClosed_eq ?_ continuous_const)
        (isClosed_iInter fun a => isClosed_iInter fun b => isClosed_eq
          (Continuous.mul ?_ (freq_cont114 a b))
          (Continuous.mul ?_ (freq_cont114 b a)))))
  all_goals unfold cell; fun_prop

theorem entropy_cont114 {A X : Type} [Fintype A] [TopologicalSpace X]
    {p : X → A → ℝ} (h : ∀ a, Continuous fun x => p x a) :
    Continuous fun x => entropy (p x) := by
  unfold entropy
  exact (continuous_finsetSum _ fun a _ => Real.continuous_mul_log.comp (h a)).neg

theorem phi_cont114 :
    Continuous fun Z : Data114 d q => phi Z.1 Z.2 := by
  unfold phi
  refine Continuous.sub (Continuous.add (entropy_cont114 fun a => ?_)
    (continuous_finsetSum _ fun a _ =>
      Continuous.mul ?_ (entropy_cont114 fun z => ?_)))
    (continuous_const.mul (entropy_cont114 fun e => ?_))
  · unfold cell; fun_prop
  · unfold cell; fun_prop
  · fun_prop
  · unfold edgeLaw
    refine Continuous.mul ?_ (freq_cont114 e.1 e.2)
    unfold cell
    fun_prop

end PaperB.Overlap107
#print axioms PaperB.Overlap107.feasible_compact114
#print axioms PaperB.Overlap107.phi_cont114
