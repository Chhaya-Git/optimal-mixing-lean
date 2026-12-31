module
public import Start146
public import Main144

@[expose] public section

/-! The initialisation algorithm and pointwise mixing hold simultaneously for all admissible palettes, with uniform quantifiers for growing degree. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open EnsembleY50 Results110
variable {n d q : ℕ} {G : Network (Fin n)}

open Filter

theorem palette146 (h : Q d q) : test146 d q (log (d:ℝ)) := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  refine ⟨by omega,h₂,?_⟩
  rcases h₃ with h|h
  · linarith only [h]
  · linarith only [(abs_le.mp h.1).2]

theorem small_error146 {ε : ℝ} (he : 0 < ε) (hs : (18/ε)^2 ≤ (n:ℝ))
    (hn : (d:ℝ)^6 ≤ n) : 9*(d:ℝ)^3/n ≤ ε/2 := by
  have hp : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity) hs
  have hx : 18/ε*(d:ℝ)^3 ≤ (n:ℝ) := by
    apply (sq_le_sq₀ (by positivity) hp.le).mp
    rw [mul_pow,←pow_mul,sq (n:ℝ)]
    exact mul_le_mul hs hn (by positivity) hp.le
  rw [div_mul_eq_mul_div,div_le_iff₀ he] at hx
  rw [div_le_iff₀ hp]
  linarith only [hx]

theorem sampler146 {A δ : ℝ} (ha : 0 ≤ A) (hδ : 0 < δ) :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ,
      N ≤ n → ∀ d : ℕ, d₀ ≤ d → Even (n*d) → (d:ℝ)^6*log d ≤ n →
      1-ε ≤ uniform d (fun G : Network (Fin n) => starts146 d G ∧ lower144 A δ d G) := by
  obtain ⟨d₁,h₁,hs⟩ := coefficient144 ha hδ
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨d₂,h₂⟩ := eventually_atTop.1 (hl.eventually (eventually_ge_atTop (10^36:ℝ)))
  refine ⟨max d₁ d₂,h₁.trans (le_max_left _ _),?_⟩
  intro ε he
  obtain ⟨N,hN⟩ := hs (ε/2) (half_pos he)
  refine ⟨max N ⌈(18/ε)^2⌉₊,?_⟩
  intro n hn d hd hm hz
  obtain ⟨hn',hn''⟩ := max_le_iff.mp hn
  obtain ⟨hd',hd''⟩ := max_le_iff.mp hd
  have hL : 10^36 ≤ log (d:ℝ) := h₂ _ hd''
  have hw := hN (Fin n) (by simpa using hn') d hd' (by simpa using hm) (by simpa using hz)
  have hx : (d:ℝ)^6 ≤ n := (le_mul_of_one_le_right (by positivity)
    (by linarith only [hL] : 1 ≤ log (d:ℝ))).trans hz
  have hu := start_bound146 (h₁.trans hd') hL hm hx
  have ht := small_error146 he ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn'')) hx
  refine combine144 hw (U:=fun G : Network (Fin n) => starts146 d G) ?_ (fun _ h h' => ⟨h',h⟩)
  have hsum : uniform d (fun G : Network (Fin n) => starts146 d G) +
      uniform d (fun G : Network (Fin n) => ¬ starts146 d G) ≤ 1 := by
    unfold uniform
    rw [←add_div,←Nat.cast_add,Finset.card_filter_add_card_filter_not]
    exact div_le_one_of_le₀ le_rfl (by positivity)
  linarith only [hsum,hu,ht]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.palette146
#print axioms PaperB.Overlap107.small_error146
#print axioms PaperB.Overlap107.sampler146
