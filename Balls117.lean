module
public import Distance117
public import Cross117
public import Main114
public import OneProduct114

@[expose] public section

/-! Entrywise edge neighbourhoods for the two reference profiles. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {d q : ℕ}

def oneBall117 (d q : ℕ) (r : ℝ) : Set (OneData114 d q) :=
  {Z | close117 oneN117 ((q:ℝ)*((q:ℝ)-1)) Z.1 Z.2 r}

def twoBall117 (d q : ℕ) (r : ℝ) : Set (Data114 d q) :=
  {Z | close117 twoN117 ((q:ℝ)^2*((q:ℝ)-1)^2) (cell Z.1) Z.2 r}

theorem one_ball117 (hq : 3 ≤ q) (hd : q-1 ≤ d) {r : ℝ} (hr : 0 < r) :
    IsOpen (oneBall117 d q r) ∧ (oneFlat114 q,oneWord114 d) ∈ oneBall117 d q r := by
  constructor
  · simp only [oneBall117,close117,shift117,Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b =>
      isOpen_iInter_of_finite fun _ => isOpen_lt
        (((Continuous.mul ?_ (one_freq_cont114 a b)).sub continuous_const).abs)
        continuous_const
    fun_prop
  intro a b hb
  change |oneFlat114 q a * freq (oneWord114 d a) b - 1/((q:ℝ)*((q:ℝ)-1))| < r
  rw [oneFlat114,one_word_freq114 hq hd,ite_eq_left ((one_mem117 a b).mp hb),
    div_mul_div_comm,one_mul,sub_self,abs_zero]
  exact hr

theorem two_ball117 (hq : 3 ≤ q) (hd : q-1 ≤ d) {r : ℝ} (hr : 0 < r) :
    IsOpen (twoBall117 d q r) ∧ (flat114 q,productWord114 d) ∈ twoBall117 d q r := by
  constructor
  · simp only [twoBall117,close117,shift117,Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b =>
      isOpen_iInter_of_finite fun _ => isOpen_lt
        (((Continuous.mul ?_ (freq_cont114 a b)).sub continuous_const).abs)
        continuous_const
    unfold cell
    fun_prop
  intro a b hb
  change |1/(q:ℝ)^2 * freq (productWord114 d a) b - 1/((q:ℝ)^2*((q:ℝ)-1)^2)| < r
  rw [product_freq114 hq hd,ite_eq_left ((two_mem117 a b).mp hb),
    div_mul_div_comm,one_mul,sub_self,abs_zero]
  exact hr

end PaperB.Overlap107
#print axioms PaperB.Overlap107.one_ball117
#print axioms PaperB.Overlap107.two_ball117
