module
public import Main135
public import Zero136
public import Proj136

@[expose] public section

/-! Exact normalized moments and two laws for the actual cycle statistics. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter
variable {d q : ℕ}

theorem moments136 (hq : 2 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : |(d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q) :
    ∃ ε : ℝ, 0 < ε ∧
      Tendsto (fun n => sq125 (pairLaw125 d n) (normalized125 d q ε n)) (evenSizes115 d)
        (nhds (full125 (means125 d) (biases125 d q))) ∧
      ordinary125 (evenSizes115 d) (pairLaw125 d) (counts127 d) (means125 d) ∧
      weighted125 (evenSizes115 d) (pairLaw125 d) (normalized125 d q ε)
        (counts127 d) (means125 d) (biases125 d q) := by
  have hthree := (band135 hq hl hb).1
  have H := scale_of_band hthree hl rfl rfl hb
  obtain ⟨δ₁,hδ₁,hp⟩ := planted131 hthree hl hb hs
  obtain ⟨δ₂,hδ₂,hloc⟩ := local_ratio130 hthree hl hb hs
  let ε := min δ₁ δ₂
  have he : 0 < ε := lt_min hδ₁ hδ₂
  have ht := (hloc ε he (min_le_right _ _)).add H.sharp135
  simp only [sub_add_cancel,zero_add] at ht
  have hp' : ∀ n σ, 0 ≤ pairLaw125 d n σ := fun _ => (uniform_law125 _).nn
  refine ⟨ε,he,?_,ordinary_of126 (Eventually.of_forall hp') (ordinary129 H.params117.2.2.1),
    weighted_of126 (Eventually.of_forall hp') (Eventually.of_forall (normalized_nn126 d q ε))
      (hp ε he (min_le_left _ _))⟩
  simp only [exact_ratio126]
  exact ht

def noShort136 {k : ℕ} (x : Fin k → ℕ) : Prop :=
  ∀ i : Fin k, i.val < 2 → x i = 0

theorem prefix_simple136 {k n : ℕ} (hk : 2 ≤ k) (h : Even (n*d)) (σ : space125 d n) :
    noShort136 (prefix125 (counts127 d) k n σ) ↔ simple125 d n σ := by
  rw [simple136 d n h σ]
  constructor
  · exact fun he => ⟨he ⟨0,by omega⟩ (by simp),he ⟨1,by omega⟩ (by simp)⟩
  rintro ⟨h₀,h₁⟩ i hi
  unfold prefix125
  rcases (show i.val = 0 ∨ i.val = 1 by omega) with hi|hi
  · rw [hi,h₀]
  rw [hi,h₁]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.moments136
#print axioms PaperB.Overlap107.prefix_simple136
