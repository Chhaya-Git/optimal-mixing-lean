module
public import JSUpperGap
public import JSUpperCover

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : Cell q → (Fin d → Cell q) → ℝ}

theorem Profile.upperRate (D : Profile x P) (hl : 10^36 ≤ log (d:ℝ))
    (hb : upperZone150 d q) :
    phi x P ≤ 2*Draw84.rate d q ∧ (phi x P = 2*Draw84.rate d q → Independent x P) := by
  rcases lt_or_ge (phi x P) (2*Draw84.rate d q) with h|h
  · exact ⟨h.le,fun he => (h.ne he).elim⟩
  have H := upperScale hl hb
  have W := H.toWideScale
  have hz := D.upperFlat H W.covers113 h
  have hs : 0 ≤ Draw84.rate d q := by linarith only [H.margin,H.big]
  obtain ⟨he,hi⟩ := D.flat_unique_wide W hs hz (W.covers113 D (flat_aligned D.bal hz)) h
  exact ⟨he.le,fun _ => hi⟩

theorem Profile.upperStrict (D : Profile x P) (hl : 10^36 ≤ log (d:ℝ))
    (hb : upperZone150 d q) (hn : ¬ Independent x P) :
    phi x P < 2*Draw84.rate d q := by
  obtain ⟨hu,he⟩ := D.upperRate hl hb
  exact lt_of_le_of_ne hu (fun h => hn (he h))

theorem wide_of_upper {d q : ℕ} (_hq : 3 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : upperZone150 d q) :
    WideScale d q (log (d:ℝ)+10) ((d:ℝ)/q) :=
  (upperScale hl hb).toWideScale

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Profile.upperRate
#print axioms PaperB.Overlap107.Profile.upperStrict
