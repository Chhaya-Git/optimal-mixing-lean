module
public import Paley123
public import Floor122

@[expose] public section

/-! A uniform positive chance for a balanced count of order exp(n s)
in the pairing model. Only the first local mean needs a lower bound. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

theorem chance123 {d q : ℕ} (hq : 3 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : |(d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q)
    (h : localLower122 oneN117 (mOne117 q) (oneμ118 d q)) :
    ∃ δ a p : ℝ, 0 < δ ∧ 0 < a ∧ 0 < p ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ → ∃ n₀ : ℕ,
      ∀ (V J : Type) [Fintype V] [Nonempty V] [Fintype J]
        (e : J × Bool ≃ V × Fin d), n₀ ≤ Fintype.card V →
      p ≤ (∑ σ : Equiv.Perm (V × Fin d),
        if a ≤ exp (-((Fintype.card V:ℝ)*Draw84.rate d q)) * balancedCount118 e σ q ε
        then (1:ℝ) else 0) / Fintype.card (Equiv.Perm (V × Fin d)) := by
  obtain ⟨a,ha,n₁,h₁⟩ := h
  obtain ⟨δ₁,hδ₁,hfirst⟩ := moments118 hq hl hb hs
  obtain ⟨δ₂,K,hδ₂,hK,hsecond⟩ := moment_upper121 hq hl hb hs
  refine ⟨min δ₁ δ₂,a/2/2,(a/2)^2/(4*K),by positivity,by positivity,by positivity,?_⟩
  intro ε he hε
  obtain ⟨hε₁,hε₂⟩ := le_min_iff.mp hε
  obtain ⟨n₂,h₂⟩ := hfirst ε he hε₁ 0 (a/2) (half_pos ha)
  obtain ⟨n₃,h₃⟩ := hsecond ε he hε₂
  refine ⟨max n₁ (max n₂ n₃),?_⟩
  intro V J _ _ _ e hV
  obtain ⟨hV₁,hV'⟩ := max_le_iff.mp hV
  obtain ⟨hV₂,hV₃⟩ := max_le_iff.mp hV'
  refine paley123 e ε ((Fintype.card V:ℝ)*Draw84.rate d q) (half_pos ha) hK ?_ ?_
  · have hnear := (h₂ V J e hV₂).1
    simp only [pow_zero,one_mul,neg_mul] at hnear
    linarith only [(abs_lt.mp hnear).1,h₁ V J e hV₁]
  rw [show -(2*((Fintype.card V:ℝ)*Draw84.rate d q)) =
    -(Fintype.card V:ℝ)*(2*Draw84.rate d q) by ring]
  exact (h₃ V J e hV₃).2

end PaperB.Overlap107
#print axioms PaperB.Overlap107.chance123
