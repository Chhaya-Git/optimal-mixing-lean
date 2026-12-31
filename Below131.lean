module
public import Directed131

@[expose] public section

/-! The predicted cycle correction is an unconditional lower bound on the limit inferior of the central ratio. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter

theorem below131 {d q : ℕ} (hq : 3 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : |(d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q)
    {b : ℝ} (hbelow : b < full125 (means125 d) (biases125 d q)) :
    ∀ᶠ n in evenSizes115 d, b < local130 d q n := by
  obtain ⟨δ₁,hδ₁,hp⟩ := planted131 hq hl hb hs
  obtain ⟨δ₂,hδ₂,hloc⟩ := local_ratio130 hq hl hb hs
  let ε := min δ₁ δ₂
  have he : 0 < ε := lt_min hδ₁ hδ₂
  have ht := hloc ε he (min_le_right _ _)
  have hpl := hp ε he (min_le_left _ _)
  have H := scale_of_band hq hl rfl rfl hb
  have hp' : ∀ n σ, 0 ≤ pairLaw125 d n σ := fun _ => (uniform_law125 _).nn
  have ho : ordinary125 (evenSizes115 d) (pairLaw125 d) (counts127 d) (means125 d) :=
    ordinary_of126 (Eventually.of_forall hp') (ordinary129 H.params117.2.2.1)
  have hw : weighted125 (evenSizes115 d) (pairLaw125 d) (normalized125 d q ε)
      (counts127 d) (means125 d) (biases125 d q) :=
    weighted_of126 (Eventually.of_forall hp')
      (Eventually.of_forall (normalized_nn126 d q ε)) hpl
  obtain ⟨c,hc,hc'⟩ := exists_between hbelow
  filter_upwards [below130 hp' H.square125 ho hw hc',
    ht.eventually (gt_mem_nhds (sub_pos.mpr hc))] with n hn hn'
  rw [exact_ratio126] at hn
  change ratio126 d q ε n - local130 d q n < c-b at hn'
  linarith only [hn,hn']

end PaperB.Overlap107
#print axioms PaperB.Overlap107.below131
