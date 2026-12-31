module
public import Small117

@[expose] public section

/-! At any fixed inverse power scale both normalized moments for a uniform pairing can be restricted to the central edge window. The second moment still uses the indicated fixed tolerance on colour counts. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter
variable {d q : ℕ}

theorem tails117 (hq : 3 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : |(d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (k : ℕ) (η : ℝ), 0 < η → ∃ n₀ : ℕ,
      ∀ (V J : Type) [Fintype V] [Nonempty V] [Fintype J]
        (e : J × Bool ≃ V × Fin d), n₀ ≤ Fintype.card V →
      let n := Fintype.card V
      (n:ℝ)^k * exp (-(n:ℝ)*Draw84.rate d q) *
        pairMean115 e (singleSet115 V d q (oneBall117 d q (window117 n))ᶜ) < η ∧
      (n:ℝ)^k * exp (-(n:ℝ)*(2*Draw84.rate d q)) *
        pairMean115 e (pairedSet115 V d q
          {Z | Z ∉ twoBall117 d q (window117 n) ∧ near114 Z.1 ε}) < η := by
  obtain ⟨ε,hε,hw⟩ := window_gap117 hq hl hb hs
  obtain ⟨_,_,hd,h₁,h₂⟩ := (scale_of_band hq hl rfl rfl hb).params117
  refine ⟨ε,hε,?_⟩
  intro k η hη
  obtain ⟨n₀,hn⟩ := eventually_atTop.1 (hw.and
    ((window_small117 q d k h₁ hη).and (window_small117 (q*q) d k h₂ hη)))
  refine ⟨n₀,?_⟩
  intro V J _ _ _ e hV
  obtain ⟨⟨ha,hb'⟩,h₃,h₄⟩ := hn _ hV
  dsimp only
  rw [pairMean_eq115,pairMean_eq115]
  constructor
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (h₃ (Draw84.rate d q))
    exact single_count115 e hd (fun Z hz ho => ha Z hz ho)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (h₄ (2*Draw84.rate d q))
  exact paired_count115 e hd (fun Z hz ho => hb' Z hz ho.1 ho.2)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.tails117
