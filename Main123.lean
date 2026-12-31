module
public import WindowLower123
public import Chance123
public import Main122

@[expose] public section

/-! The balanced simultaneous covering count is exponentially large with probability bounded away from zero on uniform pairings. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

theorem Scale.locals123 {d q : ℕ} {ℓ r : ℝ} (H : Scale d q ℓ r) :
    (localLower122 oneN117 (mOne117 q) (oneμ118 d q) ∧
      bounded121 oneN117 (mOne117 q) (oneμ118 d q)) ∧
    (localLower122 twoN117 (mTwo117 q) (twoμ118 d q) ∧
      bounded121 twoN117 (mTwo117 q) (twoμ118 d q)) :=
  ⟨⟨H.one_model120.local_lower H.returns122.1.1,H.one_model120.bounded⟩,
   ⟨H.two_model120.local_lower H.returns122.2.1,H.two_model120.bounded⟩⟩

theorem pairing_chance123 {d q : ℕ} (hq : 3 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : |(d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q) :
    ∃ δ a p : ℝ, 0 < δ ∧ 0 < a ∧ 0 < p ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ → ∃ n₀ : ℕ,
      ∀ (V J : Type) [Fintype V] [Nonempty V] [Fintype J]
        (e : J × Bool ≃ V × Fin d), n₀ ≤ Fintype.card V →
      p ≤ (∑ σ : Equiv.Perm (V × Fin d),
        if a ≤ exp (-((Fintype.card V:ℝ)*Draw84.rate d q)) * balancedCount118 e σ q ε
        then (1:ℝ) else 0) / Fintype.card (Equiv.Perm (V × Fin d)) := by
  exact chance123 hq hl hb hs (scale_of_band hq hl rfl rfl hb).locals123.1.1

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.locals123
#print axioms PaperB.Overlap107.pairing_chance123
