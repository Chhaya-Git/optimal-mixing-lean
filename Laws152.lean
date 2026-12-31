module
public import Window152

@[expose] public section

/-! A single family of independent Poisson variables realizes the separate limiting distributions at each palette. The convergence statement is marginal. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter Results110 EnsembleY50
variable {d q n a b : ℕ} {A δ γ : ℝ}
open MeasureTheory ProbabilityTheory

def marginals152 (d : ℕ) : Prop :=
    ∃ Ω : Type, ∃ _ : MeasurableSpace Ω, ∃ μ : Measure Ω, ∃ X : ℕ → Ω → ℕ,
    ∃ hp : IsProbabilityMeasure μ,
      (∀ i, Measurable (X i)) ∧ iIndepFun X μ ∧
      (∀ i n, μ.real {ω | X i ω = n} = pois125 (means125 d i) n) ∧
      ∀ q, positive137 d q →
      Tendsto (countsLaw138 d q) (evenSizes115 d)
        (nhds (ProbabilityMeasure.map (⟨μ,hp⟩ : ProbabilityMeasure Ω) (limit138 d q X))) ∧
      (∀ᵐ ω ∂μ, HasProd (fun i => cycleFactor138 d q (i+2) (X (i+2) ω))
        (tail138 d q 2 (fun i => X (i+2) ω)) ∧ 0 < limit138 d q X ω) ∧
      (∀ c : ℝ, ¬ ∀ᵐ ω ∂μ, limit138 d q X ω = c)

theorem shared152 (hl : 10^36 ≤ log (d:ℝ)) (e : endpoints140 d a b) :
    marginals152 d := by
  have h := e.lower.1
  have H := scale_of_band (band135 h.1 hl h.2.1).1 hl rfl rfl h.2.1
  obtain ⟨Ω,m,μ,X,hp,hm,hi,hx⟩ := space138 (means125 d) (fun i => (H.means_pos138 i).le)
  exact ⟨Ω,m,μ,X,hp,hm,hi,hx,fun _ hq =>
    distribution138 hq.1 hl hq.2.1 hq.2.2 hm hi hx⟩

theorem bounded152 (hl : 10^36 ≤ log (d:ℝ))
    (h : likely137 d (joint152 A δ γ d a b)) {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in evenSizes115 d,
      1-ε ≤ uniform d (fun G : Network (Fin n) =>
        joint152 A δ γ d a b n G ∧
        ∀ q, positive137 d q →
          exp (n*Draw84.rate d q-B) < Y115 q G ∧
          Y115 q G < exp (n*Draw84.rate d q+B)) := by
  obtain ⟨B,hB,h₁⟩ := tight147 hl (half_pos he)
  refine ⟨B,hB,?_⟩
  filter_upwards [h₁,h.eventually (lt_mem_nhds (by linarith only [he] :
    1-ε/2 < (1:ℝ)))] with n hn ht
  have hh : 1-ε/2 ≤ uniform d (joint152 A δ γ d a b n) := le_of_lt ht
  refine combine144 hh
    (U:=fun G : Network (Fin n) => ∀ q, positive137 d q → ¬outlier147 d q B G)
    ((umono135 d ?_).trans hn.le) ?_
  · intro G hG
    push Not at hG
    exact hG
  intro G hG hb
  refine ⟨hG,fun q hq => ?_⟩
  obtain ⟨hpos,hab⟩ := not_or.mp (hb q hq)
  have hy : 0 < Y115 q G := lt_of_le_of_ne (by rw [count135]; positivity) (Ne.symm hpos)
  obtain ⟨hlo,hhi⟩ := abs_lt.mp (lt_of_not_ge hab)
  exact ⟨(lt_log_iff_exp_lt hy).mp (by linarith only [hlo]),
    (log_lt_iff_lt_exp hy).mp (by linarith only [hhi])⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.shared152
#print axioms PaperB.Overlap107.bounded152
