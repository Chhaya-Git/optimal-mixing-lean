module
public import Bounded121
public import LowerWeight121
public import ComplexBounds121

@[expose] public section

/-! The first two normalized moments of the balanced count on uniform pairings are bounded. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {d q : ℕ}

theorem moment_upper121 (hq : 3 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : |(d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ → ∃ n₀ : ℕ,
      ∀ (V J : Type) [Fintype V] [Nonempty V] [Fintype J]
        (e : J × Bool ≃ V × Fin d), n₀ ≤ Fintype.card V →
      let n := Fintype.card V
      exp (-(n:ℝ)*Draw84.rate d q) * moment118 e q ε 1 ≤ K ∧
      exp (-(n:ℝ)*(2*Draw84.rate d q)) * moment118 e q ε 2 ≤ K := by
  have H := scale_of_band hq hl rfl rfl hb
  obtain ⟨δ,hδ,hm⟩ := moments118 hq hl hb hs
  obtain ⟨A,hA,n₁,h₁⟩ := H.one_model120.bounded
  obtain ⟨B,hB,n₂,h₂⟩ := H.two_model120.bounded
  refine ⟨δ,A+B+1,hδ,by positivity,?_⟩
  intro ε he hεδ
  obtain ⟨n₀,hn⟩ := hm ε he hεδ 0 1 one_pos
  refine ⟨max n₀ (max n₁ n₂),?_⟩
  intro V J _ _ _ e hV
  obtain ⟨hV₀,hV'⟩ := max_le_iff.mp hV
  obtain ⟨hV₁,hV₂⟩ := max_le_iff.mp hV'
  have hx := hn V J e hV₀
  simp only [pow_zero,one_mul] at hx
  dsimp only
  constructor
  · linarith only [(abs_lt.mp hx.1).2,h₁ V J e hV₁,hB]
  linarith only [(abs_lt.mp hx.2).2,h₂ V J e hV₂,hA]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.moment_upper121
