module
public import Weak138

@[expose] public section

/-! The probability law of the exponentially rescaled isolation count.
At parameters where no regular graph exists we use a point mass at zero. -/
noncomputable section
open scoped Classical ENNReal
namespace PaperB.Overlap107
open MeasureTheory Filter Real Finset EnsembleY50
variable {d q n : ℕ}

def sample138 {A : Type} (S : Finset A) (g : A → ℝ) : ProbabilityMeasure ℝ :=
  ⟨if S.card = 0 then Measure.dirac 0
  else (S.card:ℝ≥0∞)⁻¹ • ∑ x ∈ S, Measure.dirac (g x), by
    split
    · infer_instance
    next h =>
      constructor
      rw [Measure.smul_apply,Measure.finsetSum_apply,smul_eq_mul]
      simp only [measure_univ,sum_const,nsmul_eq_mul,mul_one]
      exact ENNReal.inv_mul_cancel (by exact_mod_cast h) (by simp)⟩

theorem sample_mean138 {A : Type} {S : Finset A} (h : S.card ≠ 0) (g : A → ℝ) (f : ℝ → ℝ) :
    (∫ x, f x ∂(sample138 S g : Measure ℝ)) = (∑ a ∈ S, f (g a)) / S.card := by
  change (∫ x, f x ∂(if S.card = 0 then Measure.dirac 0 else (S.card:ℝ≥0∞)⁻¹ • ∑ a ∈ S, Measure.dirac (g a))) = _
  rw [ite_eq_right h]
  rw [integral_smul_measure,integral_finsetSum_measure (fun _ _ => integrable_dirac (by simp))]
  simp only [integral_dirac,ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul,inv_mul_eq_div]

def countsLaw138 (d q n : ℕ) : ProbabilityMeasure ℝ :=
  sample138 (ensemble (Fin n) d)
    (fun G => exp (-((n:ℝ)*Draw84.rate d q)) * Y115 q G)

theorem counts_mean138 (h : (ensemble (Fin n) d).card ≠ 0) (q : ℕ) (f : ℝ → ℝ) :
    (∫ x, f x ∂(countsLaw138 d q n : Measure ℝ)) = graphTest136 d q f n := by
  unfold countsLaw138 graphTest136 graphMean136
  exact sample_mean138 h _ f

theorem graphs_exist138 (hd : 0 < d) :
    ∀ᶠ n in evenSizes115 d, (ensemble (Fin n) d).card ≠ 0 := by
  filter_upwards [even_eventually125 d,(eventually_ge_atTop (4*(d+1))).filter_mono
    (evenSizes115.le d)] with n hn hsize
  have hp := (exp_pos _).trans_le (simple_lower136 hn hd hsize)
  have he := graph136 hn (fun _ => 1)
  intro hz
  simp only [graphMean136,hz,Nat.cast_zero,div_zero,mul_zero,mul_ite,mul_one] at he
  exact hp.ne' he

theorem counts_weak138 {Q : ProbabilityMeasure ℝ}
    (he : ∀ᶠ n in evenSizes115 d, (ensemble (Fin n) d).card ≠ 0)
    (h : ∀ f : ℝ → ℝ, (∀ x y, |f x - f y| ≤ |x-y|) →
      Tendsto (graphTest136 d q f) (evenSizes115 d) (nhds (∫ x, f x ∂(Q : Measure ℝ)))) :
    Tendsto (countsLaw138 d q) (evenSizes115 d) (nhds Q) := by
  have : (evenSizes115 d).IsCountablyGenerated := by unfold evenSizes115; infer_instance
  apply weak138
  intro f hf
  apply (h f hf).congr'
  filter_upwards [he] with n hn
  exact (counts_mean138 hn q f).symm

end PaperB.Overlap107
#print axioms PaperB.Overlap107.sample_mean138
#print axioms PaperB.Overlap107.counts_mean138
#print axioms PaperB.Overlap107.graphs_exist138
#print axioms PaperB.Overlap107.counts_weak138
