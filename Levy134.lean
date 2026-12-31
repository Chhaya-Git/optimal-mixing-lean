module
public import Mass133
public import Mathlib.MeasureTheory.Measure.LevyConvergence

@[expose] public section

/-! Lévy continuity on admissible sizes. Off the parity class, extend the sequence by the target law. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open MeasureTheory Filter

theorem levy134 {B : Type} [Fintype B] {d : ℕ}
    {ρ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ B)}
    {ν : ProbabilityMeasure (EuclideanSpace ℝ B)}
    (h : ∀ t, Tendsto (fun n => charFun (ρ n : Measure (EuclideanSpace ℝ B)) t) (evenSizes115 d) (nhds (charFun (ν : Measure (EuclideanSpace ℝ B)) t))) :
    Tendsto ρ (evenSizes115 d) (nhds ν) := by
  let σ := fun n : ℕ => if Even (n*d) then ρ n else ν
  have hs : Tendsto σ atTop (nhds ν) := by
    apply ProbabilityMeasure.tendsto_of_tendsto_charFun
    intro t
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have he := Metric.tendsto_nhds.mp (h t) ε hε
    rw [evenSizes115,eventually_inf_principal] at he
    filter_upwards [he] with n hn
    by_cases hN : Even (n*d)
    · simpa only [σ,ite_eq_left hN] using hn hN
    simp only [σ,ite_eq_right hN,dist_self,hε]
  refine (hs.mono_left (evenSizes115.le d)).congr' ?_
  filter_upwards [even_eventually125 d] with n hn
  exact ite_eq_left hn

end PaperB.Overlap107
#print axioms PaperB.Overlap107.levy134
