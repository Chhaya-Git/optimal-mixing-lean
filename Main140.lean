module
public import Range140

@[expose] public section

/-! The two endpoints and a density-one conclusion. The only external hypothesis in the all-feasible statement concerns smaller palettes. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Results110 Filter
variable {d a b q : ℕ}

def exceptional140 (d : ℕ) := ∃ a b, endpoints140 d a b ∧ a+2 = b

theorem density140 {D : ℕ} (hD : 100 ≤ log (D:ℝ)) :
    (((range (D+1)).filter exceptional140).card:ℝ) ≤ 2*(D:ℝ)/log (D:ℝ) := by
  refine le_trans ?_ (Draw84.exceptional_degrees D hD)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro d hd
  obtain ⟨hm,a,b,h,hg⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨hm,a+1,h.between hg⟩

theorem negligible140 :
    Tendsto (fun D : ℕ => (((range (D+1)).filter exceptional140).card:ℝ)/D)
      atTop (nhds 0) := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop (a:=(2:ℝ)) hl) (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [hl.eventually (eventually_ge_atTop 100),eventually_gt_atTop 0] with D hD hp
  refine (div_le_div_of_nonneg_right (density140 hD) (Nat.cast_nonneg D)).trans_eq ?_
  change 2*(D:ℝ)/log (D:ℝ)/D = 2 / log (D:ℝ)
  rw [div_right_comm,mul_div_cancel_right₀ _ (by positivity)]

theorem band_range140 :
    ∀ᶠ d : ℕ in atTop, ∃ a b, endpoints140 d a b ∧
      (¬exceptional140 d → a+1=b) ∧
      b ≤ ⌈(d:ℝ)/(log d - 2*log (log d) + log 2)⌉₊ ∧
      likely137 d (local140 d a b) := by
  filter_upwards [local_range140,(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (10^36:ℝ))] with d hd hl
  obtain ⟨a,b,h⟩ := endpoints_exist140 hl
  exact ⟨a,b,h,fun he => h.gap.resolve_right (fun hg => he ⟨a,b,h,hg⟩),h.upper_le hl,hd a b h⟩

theorem full_range140 (hjs : ∀ᶠ d : ℕ in atTop, likely137 d (below140 d)) :
    ∀ᶠ d : ℕ in atTop, ∃ a b, endpoints140 d a b ∧
      (¬exceptional140 d → a+1=b) ∧
      b ≤ ⌈(d:ℝ)/(log d - 2*log (log d) + log 2)⌉₊ ∧
      likely137 d (full140 d a b) := by
  filter_upwards [band_range140,hjs,(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (10^36:ℝ))] with d hd hj hl
  obtain ⟨a,b,e,he,hc,h⟩ := hd
  exact ⟨a,b,e,he,hc,sufficient140 hl e h hj⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.density140
#print axioms PaperB.Overlap107.negligible140
#print axioms PaperB.Overlap107.band_range140
#print axioms PaperB.Overlap107.full_range140
