module
public import Bridge125

@[expose] public section

/-! With the three limit inputs, the normalized number of isolated states stays bounded away from zero in probability. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter

theorem small_count125 {d q : ℕ} (hq : 3 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : |(d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ → data125 d q ε →
      ∀ η : ℝ, 0 < η → ∃ z : ℝ, 0 < z ∧ ∀ᶠ n in evenSizes115 d,
        EnsembleY50.uniform d (fun G : Network (Fin n) =>
          exp (-((n:ℝ)*Draw84.rate d q)) * Y115 q G ≤ z) < η := by
  have H := scale_of_band hq hl rfl rfl hb
  obtain ⟨δ,a,hδ,ha,hf⟩ := first_floor125 hq hl hb hs
  refine ⟨δ,hδ,?_⟩
  intro ε he hε hdata η hη
  obtain ⟨n₀,h₀⟩ := hf ε he hε
  obtain ⟨hB,Y,hg,hP,hQ⟩ := hdata
  have hp : ∀ᶠ n in evenSizes115 d, Law (pairLaw125 d n) :=
    Eventually.of_forall fun n => uniform_law125 _
  obtain ⟨b,hb',hu⟩ := H.condition125 hp hg hB hP hQ
    (mul_pos (exp_pos (-4*(d:ℝ)^2)) hη)
  refine ⟨a*b,mul_pos ha hb',?_⟩
  filter_upwards [even_eventually125 d,evenSizes115.room d,hu,
    (eventually_ge_atTop n₀).filter_mono (evenSizes115.le d)] with n h hn ht hN
  have hi : 0 < n := by have := hn.1; omega
  have : Nonempty (Fin n) := ⟨⟨0,hi⟩⟩
  have hf' := h₀ (Fin n) (Fin (n*d/2)) (deal125 h) (by simpa only [Fintype.card_fin] using hN)
  rw [Fintype.card_fin] at hf'
  apply lt_of_mul_lt_mul_left _ (exp_pos (-4*(d:ℝ)^2)).le
  exact (lower_bridge125 H.params117.2.2.1 h hn.1 ha hb' hf').trans_lt ht

end PaperB.Overlap107
#print axioms PaperB.Overlap107.small_count125
