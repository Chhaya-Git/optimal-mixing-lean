module
public import Pascal126

@[expose] public section

/-! Alternating truncations sandwich a sequence without requiring uniform control in the truncation parameter. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter
theorem squeeze126 {ι : Type} {l : Filter ι} {F : ℕ → ι → ℝ} {f : ι → ℝ} {B : ℕ → ℝ} {b : ℝ}
    (ht : Tendsto B atTop (nhds b))
    (hF : ∀ s, Tendsto (F s) l (nhds (B s)))
    (hb : ∀ s : ℕ, ∀ᶠ n in l, F (2*s+1) n ≤ f n ∧ f n ≤ F (2*s) n) :
    Tendsto f l (nhds b) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro x hx
    obtain ⟨s,hs⟩ := eventually_atTop.mp (ht.eventually (lt_mem_nhds hx))
    filter_upwards [hb s,(hF (2*s+1)).eventually
      (lt_mem_nhds (hs (2*s+1) (by omega)))] with n hn h
    exact h.trans_le hn.1
  intro x hx
  obtain ⟨s,hs⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hx))
  filter_upwards [hb s,(hF (2*s)).eventually
    (gt_mem_nhds (hs (2*s) (by omega)))] with n hn h
  exact hn.2.trans_lt h

end PaperB.Overlap107
#print axioms PaperB.Overlap107.squeeze126
