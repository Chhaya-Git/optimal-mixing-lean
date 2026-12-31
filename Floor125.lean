module
public import Main123

@[expose] public section

/-! The first moment is uniformly bounded below after the exponential
normalisation. This converts absolute lower tails into relative ones. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1600000

theorem first_floor125 {d q : ℕ} (hq : 3 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : |(d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q) :
    ∃ δ a : ℝ, 0 < δ ∧ 0 < a ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ → ∃ n₀ : ℕ,
      ∀ (V J : Type) [Fintype V] [Nonempty V] [Fintype J]
        (e : J × Bool ≃ V × Fin d), n₀ ≤ Fintype.card V →
      a ≤ exp (-((Fintype.card V:ℝ)*Draw84.rate d q)) * moment118 e q ε 1 := by
  have H := scale_of_band hq hl rfl rfl hb
  obtain ⟨a,ha,n₁,h₁⟩ := H.locals123.1.1
  obtain ⟨δ,hδ,hfirst⟩ := moments118 hq hl hb hs
  refine ⟨δ,a/2,hδ,half_pos ha,?_⟩
  intro ε he hε
  obtain ⟨n₂,h₂⟩ := hfirst ε he hε 0 (a/2) (half_pos ha)
  refine ⟨max n₁ n₂,?_⟩
  intro V J _ _ _ e hV
  obtain ⟨hV₁,hV₂⟩ := max_le_iff.mp hV
  have hnear := (h₂ V J e hV₂).1
  simp only [pow_zero,one_mul,neg_mul] at hnear
  linarith only [(abs_lt.mp hnear).1,h₁ V J e hV₁]

theorem normalized_le125 {V J : Type} [Fintype V] {d q : ℕ}
    (e : J × Bool ≃ V × Fin d) (σ : Equiv.Perm (V × Fin d))
    {ε r a b : ℝ} (ha : 0 < a) (hf : a ≤ exp (-r) * moment118 e q ε 1)
    (hb : 0 < b) (h : exp (-r) * balancedCount118 e σ q ε ≤ a*b) :
    balancedCount118 e σ q ε / moment118 e q ε 1 ≤ b := by
  have hp : 0 < moment118 e q ε 1 := pos_of_mul_pos_right (ha.trans_le hf) (exp_pos _).le
  rw [div_le_iff₀ hp]
  apply le_of_mul_le_mul_left _ (exp_pos (-r))
  exact (h.trans (mul_le_mul_of_nonneg_right hf hb.le)).trans_eq (by ring)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.first_floor125
#print axioms PaperB.Overlap107.normalized_le125
