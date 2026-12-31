module
public import Palette139

@[expose] public section

/-! Single high-probability event covering all tested palettes, with no upper cutoff on the number of colours. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Results110 Filter
variable {d : ℕ}

theorem likely137.regular {A B : ∀ n, Network (Fin n) → Prop}
    (ha : likely137 d A) (h : ∀ n, 0 < n → ∀ G : Network (Fin n),
      (∀ x, (G.nb x).card = d) → A n G → B n G) : likely137 d B := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ha tendsto_const_nhds _
    (Eventually.of_forall fun n => unit137 d _)
  filter_upwards [(eventually_ge_atTop 1).filter_mono (evenSizes115.le d)] with n hn
  unfold EnsembleY50.uniform
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (by positivity)
  intro G hG
  obtain ⟨hm,hg⟩ := mem_filter.mp hG
  exact mem_filter.mpr ⟨hm,h n hn G (EnsembleY50.mem.mp hm) hg⟩

theorem common_event139 :
    ∀ᶠ d : ℕ in atTop, ∀ γ : ℝ, 0 < γ →
      likely137 d (fun n G => mainSide d G ∧
        (∀ q, positive137 d q → isolated137 d q γ n G) ∧
        ∀ q, Q d q ∨ 2*d < q → mixes139 G d q) := by
  filter_upwards [simultaneous137] with d hd
  intro γ hγ
  apply (hd γ hγ).regular
  intro n hn G hr hg
  exact ⟨hg.1,hg.2,fun _ hq => palette139 hr (by simpa) hg.1 hq⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.likely137.regular
#print axioms PaperB.Overlap107.common_event139
