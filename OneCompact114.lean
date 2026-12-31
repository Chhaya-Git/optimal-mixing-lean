module
public import First114
public import Compact114

@[expose] public section

/-! Compact domain for the one-coordinate variational problem.
Weighting the word constraints by the source mass allows bounded,
arbitrary entries at sources of zero mass. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ}

abbrev OneData114 (d q : ℕ) :=
  (Fin q → ℝ) × (Fin q → (Fin d → Fin q) → ℝ)

def oneFeasible114 (d q : ℕ) : Set (OneData114 d q) :=
  Set.Icc 0 1 ∩ {Z |
    (∑ a, Z.1 a) = 1 ∧
    (∀ a, Z.1 a * ∑ z, Z.2 a z = Z.1 a) ∧
    (∀ a z, ¬ validOne114 a z → Z.1 a * Z.2 a z = 0) ∧
    ∀ a b, Z.1 a * freq (Z.2 a) b = Z.1 b * freq (Z.2 b) a}

theorem one_freq_cont114 (a b : Fin q) :
    Continuous fun Z : OneData114 d q => freq (Z.2 a) b := by
  unfold freq
  refine Continuous.div_const (continuous_finsetSum _ fun z _ =>
    continuous_finsetSum _ fun i _ => ?_) _
  by_cases h : z i = b
  · simp only [ite_eq_left h]
    fun_prop
  · simp only [ite_eq_right h]
    exact continuous_const

theorem one_feasible_compact114 : IsCompact (oneFeasible114 d q) := by
  apply isCompact_Icc.inter_right
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter (isClosed_eq ?_ continuous_const)
    (IsClosed.inter (isClosed_iInter fun a => isClosed_eq ?_ ?_)
      (IsClosed.inter (isClosed_iInter fun a => isClosed_iInter fun z =>
        isClosed_iInter fun _ => isClosed_eq ?_ continuous_const)
        (isClosed_iInter fun a => isClosed_iInter fun b => isClosed_eq
          (Continuous.mul ?_ (one_freq_cont114 a b))
          (Continuous.mul ?_ (one_freq_cont114 b a)))))
  all_goals fun_prop

theorem one_phi_cont114 :
    Continuous fun Z : OneData114 d q => onePhi114 Z.1 Z.2 := by
  unfold onePhi114
  refine Continuous.sub (Continuous.add (entropy_cont114 fun a => ?_)
    (continuous_finsetSum _ fun a _ =>
      Continuous.mul ?_ (entropy_cont114 fun z => ?_)))
    (continuous_const.mul (Continuous.add (entropy_cont114 fun a => ?_)
      (continuous_finsetSum _ fun a _ =>
        Continuous.mul ?_ (entropy_cont114 fun b => one_freq_cont114 a b))))
  all_goals fun_prop

theorem one_from_feasible114 (hq : 3 ≤ q) (hd : q-1 ≤ d)
    {Z : OneData114 d q} (h : Z ∈ oneFeasible114 d q) : OneProfile114 Z.1 Z.2 := by
  obtain ⟨⟨hn,_⟩,ht,hw,hs,hr⟩ := h
  refine ⟨hq,hd,⟨fun a => hn.1 a,ht⟩,?_,?_,hr⟩
  · intro a ha
    refine ⟨fun z => hn.2 a z, mul_left_cancel₀ ha.ne' ?_⟩
    rw [hw a,mul_one]
  · intro a ha z hz
    by_contra hbad
    exact (mul_pos ha hz).ne' (hs a z hbad)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.one_freq_cont114
#print axioms PaperB.Overlap107.one_feasible_compact114
#print axioms PaperB.Overlap107.one_phi_cont114
#print axioms PaperB.Overlap107.one_from_feasible114

