module
public import Weak134
public import Weight134

@[expose] public section

/-! Removing the cutoff and obtaining the exact constant as a Gaussian expectation. -/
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

def expMean134 {B : Type} [Fintype B] (G : Matrix B B ℝ) :=
  ∫ z, exp (energy133 (fun b => z b)) ∂(normal134 G : Measure (EuclideanSpace ℝ B))

def constant134 (N : C → Finset C) (M : ℝ) (μ : marked118 C d → ℝ) :=
  (target133 N M μ 0).re * expMean134 (residual134 N M μ)

theorem Model120.integrable134 (H : Model120 N F D M μ) (hp : peaks118 N μ)
    (hd : damped119 N μ) :
    Integrable (fun z => exp (energy133 (fun b => z b)))
      (normal134 (residual134 N M μ) : Measure (space134 N)) := by
  have := evenSizes115.infinite d
  obtain ⟨K,_,n₀,h₀⟩ := H.bounded
  apply weight134 _ ((K+1)/(target133 N M μ 0).re)
  filter_upwards [H.approx133 zero_lt_one] with L hL
  rw [le_div_iff₀ (H.positive133 hp hd),mul_comm]
  refine le_of_tendsto (H.fixed134 hp hd L) ?_
  filter_upwards [hL,even_eventually125 d,
    (eventually_ge_atTop (n₀+1)).filter_mono (evenSizes115.le d)] with n h he hn
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have hx := h₀ (Fin n) _ (deal125 he) (by rw [Fintype.card_fin]; omega)
  linarith only [hx,(abs_lt.mp h).1]

theorem Model120.full134 (H : Model120 N F D M μ) (hp : peaks118 N μ)
    (hd : damped119 N μ) : testLimit133 N M μ (constant134 N M μ) := by
  exact ⟨_,(weight_tendsto134 _ (H.integrable134 hp hd)).const_mul (target133 N M μ 0).re,
    Eventually.of_forall (H.fixed134 hp hd)⟩

theorem Model120.local134 (H : Model120 N F D M μ) (hp : peaks118 N μ)
    (hd : damped119 N μ) :
    Tendsto (fun n => localMean118 (Fin n) (Fin (n*d/2)) N M μ)
      (evenSizes115 d) (nhds (constant134 N M μ)) :=
  H.transfer133 (H.full134 hp hd)

theorem Model120.constant_pos134 (H : Model120 N F D M μ) (hp : peaks118 N μ)
    (hd : damped119 N μ) : 0 < constant134 N M μ := by
  have := evenSizes115.infinite d
  obtain ⟨a,ha,n₀,h₀⟩ := H.local_lower (H.lower hp hd)
  refine ha.trans_le (ge_of_tendsto (H.local134 hp hd) ?_)
  filter_upwards [even_eventually125 d,
    (eventually_ge_atTop (n₀+1)).filter_mono (evenSizes115.le d)] with n he hn
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  exact h₀ (Fin n) _ (deal125 he) (by rw [Fintype.card_fin]; omega)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Model120.integrable134
#print axioms PaperB.Overlap107.Model120.full134
#print axioms PaperB.Overlap107.Model120.local134
#print axioms PaperB.Overlap107.Model120.constant_pos134
