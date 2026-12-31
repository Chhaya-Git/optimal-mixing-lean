module
public import Laws152

@[expose] public section

/-! A statement for readers of Paper B. The two main conclusions, the marginal fluctuation laws and optimality in n use no external mathematical hypotheses. The lower-palette extension is separate. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter Results110 EnsembleY50
variable {d q n a b : ℕ} {A δ γ : ℝ}

def fixed152 (A δ : ℝ) (d : ℕ) : Prop :=
  marginals152 d ∧ ∃ a b, endpoints140 d a b ∧
    (¬exceptional140 d → a+1=b) ∧
    b ≤ ⌈(d:ℝ)/(log d - 2*log (log d) + log 2)⌉₊ ∧
    (∀ q, a ≤ q → q ≤ b → located141 d q) ∧
    ∀ γ : ℝ, 0 < γ →
      likely137 d (joint152 A δ γ d a b) ∧
      ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in evenSizes115 d,
        1-ε ≤ uniform d (fun G : Network (Fin n) =>
          joint152 A δ γ d a b n G ∧
          ∀ q, positive137 d q →
            exp (n*Draw84.rate d q-B) < Y115 q G ∧
            Y115 q G < exp (n*Draw84.rate d q+B))

theorem conclusion152 (ha : 0 ≤ A) (hδ : 0 < δ) :
    ∀ᶠ d : ℕ in atTop, fixed152 A δ d := by
  filter_upwards [intersection152 ha hδ,(Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (10^36:ℝ))] with d hh hl
  obtain ⟨a,b,e,h⟩ := hh
  exact ⟨shared152 hl e,a,b,e,fun hx => e.gap.resolve_right (fun he => hx ⟨a,b,e,he⟩),
    e.upper_le hl,fun _ => location141 hl e,fun γ hγ =>
      ⟨h γ hγ,fun _ he => bounded152 hl (h γ hγ) he⟩⟩

theorem main152 (ha : 0 ≤ A) (hδ : 0 < δ) :
    (∀ᶠ d : ℕ in atTop, fixed152 A δ d) ∧
    (∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ,
      N ≤ n → ∀ d : ℕ, d₀ ≤ d → Even (n*d) → (d:ℝ)^6*log d ≤ n →
      1-ε ≤ uniform d (fast151 A δ n d)) ∧
    (∀ D : ℕ, 100 ≤ log (D:ℝ) →
      (((range (D+1)).filter exceptional140).card:ℝ) ≤ 2*(D:ℝ)/log (D:ℝ)) ∧
    Tendsto (fun D : ℕ =>
      (((range (D+1)).filter (fun d => ¬deterministic147 d)).card:ℝ)/D)
      atTop (nhds 0) :=
  ⟨conclusion152 ha hδ,growing151 ha hδ,fun _ => density140,terminal_density147⟩

theorem extension152 (ha : 0 ≤ A) (hδ : 0 < δ)
    (hjs : ∀ᶠ d : ℕ in atTop, likely137 d (reduced148 d)) :
    ∀ᶠ d : ℕ in atTop, ∃ a b, endpoints140 d a b ∧
      ∀ γ : ℝ, 0 < γ → likely137 d (fun n G =>
        joint152 A δ γ d a b n G ∧ full140 d a b n G ∧
          ∀ q ≤ a, feasible140 G q → stuck152 G q) := by
  filter_upwards [intersection152 ha hδ,hjs,eventually_gt_atTop 0,(Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (10^36:ℝ))] with d hh hj hd hl
  obtain ⟨a,b,e,h⟩ := hh
  refine ⟨a,b,e,fun γ hγ => ((h γ hγ).and (reduction148 hl hj)).regular ?_⟩
  intro n hn G hr hG
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hf := local_to_full140 hl hr e hG.1.1.2.2.1 hG.2
  exact ⟨hG.1,hf,fun _ hq he => trapped150 (feasible_two140 hr hd he) (hf.2.1 _ hq he)⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.conclusion152
#print axioms PaperB.Overlap107.main152
#print axioms PaperB.Overlap107.extension152
