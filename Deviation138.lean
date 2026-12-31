module
public import Scalar138
public import Poisson138

@[expose] public section

/-! Summable expected absolute deviations of all cycle factors from triangles onwards. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {d q : ℕ} {ℓ r : ℝ} {X : ℕ → Ω → ℕ}

def factorSeq138 (d q j : ℕ) (X : ℕ → Ω → ℕ) (i : ℕ) (ω : Ω) : ℝ :=
  ratio125 (means125 d (i+j)) (biases125 d q (i+j)) (X (i+j) ω)

theorem seq_meas138 (d q j : ℕ) (hm : ∀ i, Measurable (X i)) (i : ℕ) :
    Measurable (factorSeq138 d q j X i) :=
  (measurable_of_countable (ratio125 _ _)).comp (hm (i+j))

omit [IsProbabilityMeasure μ] in
theorem seq_indep138 (d q j : ℕ) (hi : iIndepFun X μ) :
    iIndepFun (factorSeq138 d q j X) μ := by
  have h := hi.precomp (g:=fun i => i+j) (fun _ _ h => Nat.add_right_cancel h)
  exact h.comp (fun i => ratio125 (means125 d (i+j)) (biases125 d q (i+j)))
    (fun _ => measurable_of_countable _)


theorem Scale.seq138 (H : Scale d q ℓ r) {j : ℕ} (hj : 2 ≤ j)
    (hm : ∀ i, Measurable (X i))
    (hx : ∀ i n, μ.real {ω | X i ω = n} = pois125 (means125 d i) n) :
    (∀ i ω, 0 < factorSeq138 d q j X i ω) ∧
    (∀ i, Integrable (fun ω => |factorSeq138 d q j X i ω - 1|) μ) ∧
    Summable (fun i => ∫ ω, |factorSeq138 d q j X i ω - 1| ∂μ) := by
  have hn (i : ℕ) : 0 ≤ means125 d i :=
    cycleMean_nn116 H.params117.2.2.1 _
  have hd (i : ℕ) := ratio_dev138 (hm (i+j)) (hx (i+j)) (hn (i+j))
    (H.bias_pos138 (i+j) (by omega))
  refine ⟨fun i ω => ratio_pos125 _ (H.bias_pos138 (i+j) (by omega)) _,
    fun i => (hd i).1,?_⟩
  have hs := (summable_nat_add_iff
    (f:= fun i => √(exp (means125 d i * biases125 d q i ^ 2) - 1)) j).mpr H.summable138
  exact Summable.of_nonneg_of_le (fun i => integral_nonneg (fun _ => abs_nonneg _))
    (fun i => (hd i).2) hs

end PaperB.Overlap107
#print axioms PaperB.Overlap107.seq_meas138
#print axioms PaperB.Overlap107.seq_indep138
#print axioms PaperB.Overlap107.Scale.seq138
