module
public import Time151
public import Main150

@[expose] public section

/-! Optimal mixing and diameter for every tested rapid palette on the same random regular graph. The lower bounds are deterministic and hold for every feasible palette. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter Results110 EnsembleY50
variable {d q n a b : ℕ} {A δ γ : ℝ}

def fast151 (A δ : ℝ) (n d : ℕ) (G : Network (Fin n)) : Prop :=
  rapid147 A δ n d G ∧
  (∀ q, Q d q ∨ 2*d < q → optimum151 G d q) ∧
  (∀ q, Q d q → ∀ x y : G.State (Fin q),
    ∃ k : ℕ, steps149 G x y k ∧ (k:ℝ) ≤ 2 * n * sqrt (coefficient d * log q))

theorem fast_of151 {G : Network (Fin n)} (hd : 16 ≤ d) (hn : 1 < n)
    (hr : ∀ x, (G.nb x).card = d) (h : rapid147 A δ n d G) :
    fast151 A δ n d G := by
  refine ⟨h,fun q hq => timing151 (by simpa using hn) hr (by omega) ?_
    (h.2.2.2 q hq),fun _ => paths149 hd h.2.2.1.1.1⟩
  exact hq.elim (fun h => h.1) (fun _ => by omega)

theorem growing151 (ha : 0 ≤ A) (hδ : 0 < δ) :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ,
      N ≤ n → ∀ d : ℕ, d₀ ≤ d → Even (n*d) → (d:ℝ)^6*log d ≤ n →
      1-ε ≤ uniform d (fast151 A δ n d) := by
  obtain ⟨D,hD,H⟩ := growing147 ha hδ
  refine ⟨D,hD,fun ε he => ?_⟩
  obtain ⟨N,hN⟩ := H ε he
  refine ⟨max 2 N,fun n hn d hd he hn' => (hN n ((le_max_right _ _).trans hn)
    d hd he hn').trans (uniform_mono147 ?_)⟩
  exact fun _ => fast_of151 (hD.trans hd) ((le_max_left _ _).trans hn)

theorem fixed151 (ha : 0 ≤ A) (hδ : 0 < δ) :
    ∀ᶠ d : ℕ in atTop, ∃ a b, endpoints140 d a b ∧
      ∀ γ : ℝ, 0 < γ → likely137 d
        (fun n G => paper147 A δ γ d a b n G ∧ fast151 A δ n d G ∧
          ∀ q ≥ b, optimum151 G d q) := by
  filter_upwards [main147 ha hδ,fixed_of147 (Q:=fast151 A δ) (growing151 ha hδ),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (10^36:ℝ))] with d hh hf hl
  obtain ⟨a,b,e,_,_,_,h⟩ := hh
  refine ⟨a,b,e,fun γ hγ => (((h γ hγ).1.and hf).mono (Eventually.of_forall ?_))⟩
  exact fun _ _ hG => ⟨hG.1,hG.2,fun q hq =>
    hG.2.2.1 q ((le_or_gt q (2*d)).imp_left (e.rapid q hq))⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.fast_of151
#print axioms PaperB.Overlap107.growing151
#print axioms PaperB.Overlap107.fixed151
