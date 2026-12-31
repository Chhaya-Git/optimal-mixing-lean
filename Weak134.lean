module
public import AtomLaw134
public import Gaussian134
public import Profile134

@[expose] public section

/-! Weak convergence of the conditional count vector to the possibly singular normal law. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C V J : Type} [Fintype C] [Fintype V] [Fintype J]
  {d : ℕ} {N : C → Finset C} {F : C → C → ℝ} {D M : ℝ}
  {μ : marked118 C d → ℝ}
open MeasureTheory Filter
variable {ν : ProbabilityMeasure (space134 N)}

theorem Model120.mass134 (H : Model120 N F D M μ) (hp : peaks118 N μ) (hd : damped119 N μ) :
    ∀ᶠ n in evenSizes115 d, 0 < mass133 N M μ n :=
  (mass_limit133 (H.limit133 hp hd)).eventually (lt_mem_nhds (H.positive133 hp hd))

theorem Model120.weak134 (H : Model120 N F D M μ) (hp : peaks118 N μ) (hd : damped119 N μ) :
    Tendsto (fun n => law134 (Fin n) N M μ) (evenSizes115 d)
      (nhds (normal134 (residual134 N M μ))) := by
  apply levy134
  intro t
  let y := fun b => t b
  have he : t = vector134 y := rfl
  rw [he,normal_char134 (residual_pos134 H hd),←ratio_char134 H hp hd]
  refine (H.normalized133 hp hd y).congr' ?_
  filter_upwards [H.mass134 hp hd] with n hn
  exact (char_eq134 H.law hn y).symm

def testMean134 {B : Type} [Fintype B] (G : Matrix B B ℝ) (L : ℝ) :=
  ∫ z, test133 L (fun b => z b) ∂(normal134 G : Measure (EuclideanSpace ℝ B))

theorem Model120.fixed134 (H : Model120 N F D M μ) (hp : peaks118 N μ)
    (hd : damped119 N μ) (L : ℝ) :
    Tendsto (fun n => sample133 (Fin n) N M μ (test133 L)) (evenSizes115 d)
      (nhds ((target133 N M μ 0).re * testMean134 (residual134 N M μ) L)) := by
  have h := test_tendsto134 (H.weak134 hp hd) L
  refine ((mass_limit133 (H.limit133 hp hd)).mul h).congr' ?_
  filter_upwards [H.mass134 hp hd] with n hn
  exact test_eq134 H.law hn L

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Model120.mass134
#print axioms PaperB.Overlap107.Model120.weak134
#print axioms PaperB.Overlap107.Model120.fixed134
