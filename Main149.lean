module
public import Diameter149
public import Main148

@[expose] public section

/-! Linear recolouring distance, simultaneously throughout the tested rapid range. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter Results110 EnsembleY50
variable {d q n a b : ℕ} {A δ γ : ℝ}

theorem paths149 {G : Network (Fin n)} (hd : 16 ≤ d) (h : mainSide d G)
    (hq : Q d q) (x y : G.State (Fin q)) :
    ∃ k : ℕ, steps149 G x y k ∧ (k:ℝ) ≤ 2 * n * sqrt (coefficient d * log q) := by
  have h2 : 2 ≤ q := hq.1
  let _ : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  have hp : 1 < (d:ℝ) := by exact_mod_cast (show 1 < d by omega)
  have hl := log_pos hp
  have hb : 0 < coefficient d := by unfold coefficient; positivity
  obtain ⟨_,hc,hls,_⟩ := h q hq
  refine ⟨_,dist_steps149 hc x y,?_⟩
  simpa only [Fintype.card_fin] using diameter149 hls hb h2 hc x y

theorem growing149 (ha : 0 ≤ A) (hδ : 0 < δ) :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ,
      N ≤ n → ∀ d : ℕ, d₀ ≤ d → Even (n*d) → (d:ℝ)^6*log d ≤ n →
      1-ε ≤ uniform d (fun G : Network (Fin n) =>
        rapid147 A δ n d G ∧ ∀ q, Q d q → ∀ x y : G.State (Fin q),
          ∃ k : ℕ, steps149 G x y k ∧ (k:ℝ) ≤ 2 * n * sqrt (coefficient d * log q)) := by
  obtain ⟨D,hD,H⟩ := growing147 ha hδ
  refine ⟨D,hD,fun ε he => ?_⟩
  obtain ⟨N,hN⟩ := H ε he
  refine ⟨N,fun n hn d hd he hn' => (hN n hn d hd he hn').trans (umono135 d ?_)⟩
  intro G h
  exact ⟨h,fun _ => paths149 (hD.trans hd) h.2.2.1.1.1⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.paths149
#print axioms PaperB.Overlap107.growing149
