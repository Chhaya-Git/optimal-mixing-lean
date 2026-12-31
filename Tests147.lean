module
public import Main146
public import Main141

@[expose] public section

/-! Moving from the uniform sampler event to fixed degree, and passing
the same probability bound to any consequence on regular graphs. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset Filter EnsembleY50
set_option maxHeartbeats 1700000
variable {A δ : ℝ}

theorem fixed_of147 {Q : ∀ n, ℕ → Network (Fin n) → Prop}
    (h : ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ,
      N ≤ n → ∀ d : ℕ, d₀ ≤ d → Even (n*d) → (d:ℝ)^6*log d ≤ n →
      1-ε ≤ uniform d (Q n d)) :
    ∀ᶠ d : ℕ in atTop, likely137 d (fun n => Q n d) := by
  obtain ⟨d₀,_,H⟩ := h
  filter_upwards [eventually_ge_atTop d₀] with d hd
  refine tendsto_order.mpr ⟨?_, fun a ha => Eventually.of_forall fun n =>
    (unit137 d (Q n d)).trans_lt ha⟩
  intro a ha
  obtain ⟨N,hN⟩ := H ((1-a)/2) (by linarith only [ha])
  filter_upwards [even_eventually125 d,(eventually_ge_atTop N).filter_mono (evenSizes115.le d),
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((d:ℝ)^6*log d))).filter_mono
      (evenSizes115.le d)] with n hn he hs
  exact lt_of_lt_of_le (by linarith only [ha]) (hN n he d hd hn hs)

theorem fixed147 (ha : 0 ≤ A) (hδ : 0 < δ) :
    ∀ᶠ d : ℕ in atTop, likely137 d (fun _ G => starts146 d G ∧ lower144 A δ d G) :=
  fixed_of147 (Q := fun _ d G => starts146 d G ∧ lower144 A δ d G) (sampler146 ha hδ)

theorem uniform_mono147 {n d : ℕ} {P Q : Network (Fin n) → Prop}
    (h : ∀ G, (∀ x, (G.nb x).card = d) → P G → Q G) : uniform d P ≤ uniform d Q := by
  unfold uniform
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (by positivity)
  intro G hG
  obtain ⟨hg,he⟩ := mem_filter.mp hG
  exact mem_filter.mpr ⟨hg,h G (EnsembleY50.mem.mp hg) he⟩

theorem uniform_reg147 (ha : 0 ≤ A) (hδ : 0 < δ)
    (Q : ∀ n, ℕ → Network (Fin n) → Prop)
    (h : ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, 0 < n → Even (n*d) → (d:ℝ)^6*log d ≤ n →
      ∀ G : Network (Fin n), (∀ x, (G.nb x).card = d) →
      starts146 d G ∧ lower144 A δ d G → Q n d G) :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ,
      N ≤ n → ∀ d : ℕ, d₀ ≤ d → Even (n*d) → (d:ℝ)^6*log d ≤ n →
      1-ε ≤ uniform d (Q n d) := by
  obtain ⟨d₁,h₁,H⟩ := sampler146 ha hδ
  obtain ⟨d₂,h₂⟩ := eventually_atTop.mp h
  refine ⟨max d₁ d₂,h₁.trans (le_max_left _ _),fun ε hε => ?_⟩
  obtain ⟨N,hN⟩ := H ε hε
  refine ⟨max N 1,fun n hn d hd hm hs => ?_⟩
  obtain ⟨hn',hp⟩ := max_le_iff.mp hn
  obtain ⟨hd',hl⟩ := max_le_iff.mp hd
  exact (hN n hn' d hd' hm hs).trans (uniform_mono147 (h₂ d hl n hp hm hs))

theorem uniform147 (ha : 0 ≤ A) (hδ : 0 < δ) (Q : ∀ n, ℕ → Network (Fin n) → Prop)
    (h : ∀ n d G, starts146 d G ∧ lower144 A δ d G → Q n d G) :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ,
      N ≤ n → ∀ d : ℕ, d₀ ≤ d → Even (n*d) → (d:ℝ)^6*log d ≤ n →
      1-ε ≤ uniform d (Q n d) :=
  uniform_reg147 ha hδ Q (Eventually.of_forall fun d n _ _ _ G _ => h n d G)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.fixed_of147
#print axioms PaperB.Overlap107.fixed147
#print axioms PaperB.Overlap107.uniform_mono147
#print axioms PaperB.Overlap107.uniform_reg147
#print axioms PaperB.Overlap107.uniform147
