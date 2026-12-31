module
public import Target131

@[expose] public section

/-! Replace the tilted disjoint-system limit by a finite sum over decorations with an explicit target. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter
variable {K : Type} [Fintype K] {q d n : ℕ} {ε : ℝ}

def average131 (ρ : Equiv.Perm K) (d q : ℕ) (ε : ℝ) (n : ℕ) : ℝ :=
  if h : Even (n*d) then
    (∑ f ∈ singleSet115 (Fin n) d q (balancedOne118 d q ε),
      volume130 (deal125 h) ρ f) /
    (Fintype.card (space125 d n) * moment118 (deal125 h) q ε 1 : ℝ)
  else 0

theorem exact131 (ρ : Equiv.Perm K) (d q : ℕ) (ε : ℝ) (n : ℕ) :
    (∑ σ, plantedLaw126 d q ε n σ * (systems128 ρ d n σ : ℝ)) =
      average131 ρ d q ε n := by
  by_cases h : Even (n*d)
  · rw [average131,dite_eq_left h]
    exact decorate130 h q ε ρ
  simp [systems128,average131,h]

theorem directed_iff131 : directed130 d q ε ↔
    ∀ (k : ℕ) (r : Fin k → ℕ),
      Tendsto (average131 (turn129 (lengths129 r)) d q ε) (evenSizes115 d)
        (nhds (((d:ℝ)-1)^(Fintype.card (pos129 (lengths129 r))) * trace_product131 d q r)) := by
  simp only [directed130,disjoint_law130,exact131,target131]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.exact131
#print axioms PaperB.Overlap107.directed_iff131
