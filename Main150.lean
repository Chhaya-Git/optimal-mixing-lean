module
public import Upper150

@[expose] public section

/-! Joint conclusion at every feasible palette. The hypotheses for the sub-band component count are displayed explicitly in inputs150. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter Results110 EnsembleY50
variable {d q n a b : ℕ} {A δ γ : ℝ}

theorem below150 {c : ℝ} (hc : 0 < c) (hi : ∀ᶠ d : ℕ in atTop, inputs150 c d) :
    ∀ᶠ d : ℕ in atTop, likely137 d (below140 d) := by
  filter_upwards [by_palette150 hc,hi,rapid_side137,(Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (10^36:ℝ))] with d h hc ht hl
  change 10^36 ≤ log (d:ℝ) at hl
  let S := (range (d+1)).filter (smallPalette140 d)
  apply (ht.all S (fun q _ G => feasible140 G q → components140 G q) (fun _ hu =>
    h hc _ (mem_filter.mp hu).2)).mono
  refine Eventually.of_forall fun _ _ hG q hq => hG.2 q (mem_filter.mpr ⟨?_,hq⟩)
  have hu : (q:ℝ) ≤ d := hq.2.trans (div_le_self (Nat.cast_nonneg _)
    (by linarith only [hl,log_small141 hl,log_nonneg (by norm_num : (1:ℝ) ≤ 2)]))
  exact mem_range.mpr (Nat.lt_succ_of_le (by exact_mod_cast hu))

theorem full150 (ha : 0 ≤ A) (hδ : 0 < δ)
    {c : ℝ} (hc : 0 < c) (hi : ∀ᶠ d : ℕ in atTop, inputs150 c d) :
    ∀ᶠ d : ℕ in atTop, ∃ a b, endpoints140 d a b ∧
      ∀ γ : ℝ, 0 < γ → likely137 d
        (fun n G => paper147 A δ γ d a b n G ∧ full140 d a b n G) :=
  smaller147 ha hδ (below150 hc hi)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.below150
#print axioms PaperB.Overlap107.full150
