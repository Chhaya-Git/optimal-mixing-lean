module
public import Joint147
public import Tests147

@[expose] public section

/-! Uniform and fixed-degree versions on the same graph. The extension to all smaller feasible palettes is stated separately. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter Results110 EnsembleY50
variable {d q n a b : ℕ} {A δ γ : ℝ}

theorem growing147 (ha : 0 ≤ A) (hδ : 0 < δ) :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ,
      N ≤ n → ∀ d : ℕ, d₀ ≤ d → Even (n*d) → (d:ℝ)^6*log d ≤ n →
      1-ε ≤ uniform d (rapid147 A δ n d) :=
  uniform_reg147 ha hδ (rapid147 A δ)
    (Eventually.of_forall fun _ _ hn _ _ _ hr hg => rapid_of147 hn hr hg)

theorem main147 (ha : 0 ≤ A) (hδ : 0 < δ) :
    ∀ᶠ d : ℕ in atTop, ∃ a b, endpoints140 d a b ∧
      (¬exceptional140 d → a+1=b) ∧
      b ≤ ⌈(d:ℝ)/(log d - 2*log (log d) + log 2)⌉₊ ∧
      (∀ q, a ≤ q → q ≤ b → located141 d q) ∧
      ∀ γ : ℝ, 0 < γ →
        likely137 d (paper147 A δ γ d a b) ∧
        (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in evenSizes115 d,
          1-ε ≤ uniform d (fun G : Network (Fin n) =>
            paper147 A δ γ d a b n G ∧
            ∀ q, positive137 d q →
              exp (n*Draw84.rate d q-B) < Y115 q G ∧
              Y115 q G < exp (n*Draw84.rate d q+B))) := by
  filter_upwards [fixed_of147 (Q:=rapid147 A δ) (growing147 ha hδ),simultaneous137,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (10^36:ℝ))] with d hr hi hl
  obtain ⟨a,b,e⟩ := endpoints_exist140 hl
  refine ⟨a,b,e,fun h => e.gap.resolve_right (fun he => h ⟨a,b,e,he⟩),
    e.upper_le hl,fun _ => location141 hl e,?_⟩
  intro γ hγ
  have h : likely137 d (paper147 A δ γ d a b) :=
    (hr.and (hi γ hγ)).mono (Eventually.of_forall fun _ _ hG =>
      paper_of147 hl e hG.1 hG.2.2)
  exact ⟨h,fun _ he => bounded147 hl h he⟩

theorem smaller147 (ha : 0 ≤ A) (hδ : 0 < δ)
    (hjs : ∀ᶠ d : ℕ in atTop, likely137 d (below140 d)) :
    ∀ᶠ d : ℕ in atTop, ∃ a b, endpoints140 d a b ∧
      ∀ γ : ℝ, 0 < γ → likely137 d
        (fun n G => paper147 A δ γ d a b n G ∧ full140 d a b n G) := by
  filter_upwards [main147 ha hδ,hjs,(Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (10^36:ℝ))] with d hd hj hl
  obtain ⟨a,b,e,_,_,_,h⟩ := hd
  refine ⟨a,b,e,?_⟩
  intro γ hγ
  apply ((h γ hγ).1.and hj).regular
  intro n hn G hr hG
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  exact ⟨hG.1,local_to_full140 hl hr e hG.1.2.2.1 hG.2⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.growing147
#print axioms PaperB.Overlap107.main147
#print axioms PaperB.Overlap107.smaller147
