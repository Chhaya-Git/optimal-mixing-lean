module
public import Family90

@[expose] public section
noncomputable section
namespace PaperB.Penalty87
open Real

/-- Compare properness on the active graph with the exact full-palette
edge term. Only the number of omitted vertices incurs a loss. -/
theorem proper_log {p q t : ℝ} (hp : 1 < p) (hpq : p ≤ q) (ht : 0 ≤ t) (hu : t ≤ 1) :
    log (1-t^2/p) ≤ log (1-1/q) + 2*(1-t)/(q-1) := by
  have hq := hp.trans_le hpq
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have h₁ : t^2 ≤ 1 := by nlinarith
  have ha : 0 < 1 - t^2/p := sub_pos.mpr ((div_lt_one hp0).mpr (h₁.trans_lt hp))
  have hb : 0 < 1 - 1/q := sub_pos.mpr ((div_lt_one hq0).mpr hq)
  have hc : t^2/q ≤ t^2/p := div_le_div_of_nonneg_left (sq_nonneg _) hp0 hpq
  have hd : 0 < q-1 := by linarith
  rw [← sub_le_iff_le_add',← log_div ha.ne' hb.ne']
  apply (log_le_sub_one_of_pos (div_pos ha hb)).trans
  calc
    _ ≤ (1-t^2/q)/(1-1/q) - 1 := by
      exact sub_le_sub (div_le_div_of_nonneg_right (sub_le_sub le_rfl hc) hb.le) le_rfl
    _ = (1-t^2)/(q-1) := by
      rw [show 1-1/q = (q-1)/q by field_simp]
      field_simp
      ring
    _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (1-t)]) hd.le

end PaperB.Penalty87
#print axioms PaperB.Penalty87.proper_log
