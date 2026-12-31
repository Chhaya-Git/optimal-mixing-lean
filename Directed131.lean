module
public import Limit131
public import Value131

@[expose] public section

/-! The planted disjoint counts converge to the predicted cyclic traces. The sharp moment ratio is not used. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter

theorem directed131 {d q : ℕ} (hq : 3 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : |(d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ → directed130 d q ε := by
  obtain ⟨δ,a,hδ,ha,h⟩ := first_floor125 hq hl hb hs
  refine ⟨δ,hδ,?_⟩
  intro ε he hε
  obtain ⟨n₀,hfloor⟩ := h ε he hε
  have hf : floor131 d q ε a := by
    filter_upwards [evenSizes115.room d,
      (eventually_ge_atTop n₀).filter_mono (evenSizes115.le d)] with n hn hN
    intro hnd
    have : Nonempty (Fin n) := ⟨⟨0,by have := hn.1; omega⟩⟩
    have hb' := hfloor (Fin n) _ (deal125 hnd) (by simpa using hN)
    simpa only [Fintype.card_fin] using hb'
  have hd : q-1 ≤ d := by have := spare114 hq hl hb; omega
  apply directed_iff131.mpr
  intro k r
  rw [← value_eq131 hq hd]
  exact limit131 hq hd _ ha hf

theorem planted131 {d q : ℕ} (hq : 3 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : |(d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ → planted127 d q ε := by
  obtain ⟨δ,hδ,ht⟩ := directed131 hq hl hb hs
  obtain ⟨b,C,hb',hC⟩ := ratio_bound130 hq hl hb hs
  have hd : 0 < d := by have := spare114 hq hl hb; omega
  refine ⟨min δ b,lt_min hδ hb',?_⟩
  intro ε he hε
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hε
  exact reduce130 hd (normalized125 d q ε) ⟨C,hC ε he h₂⟩ (ht ε he h₁)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.directed131
#print axioms PaperB.Overlap107.planted131
