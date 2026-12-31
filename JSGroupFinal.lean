module
public import JSGroupUnion
public import JSRowTransfer

@[expose] public section

/-! Summing the fixed-word estimates and absorbing the conditioning
costs leaves an absolute constant in the empty-core exponent. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107.Peel
open Finset SlotsBF50 Real Filter
set_option maxHeartbeats 1600000

variable {q n m d : ℕ} {f : Fin n → Fin q} {w : Slots m → Fin q}

theorem finite_risk (hd : 0 < d) (hz : coreZone150 d q) (hn : 0 < n)
    (hb : JSCore.balanced (JSCore.fraction d q) (JSCore.classes f))
    (hp : JSCore.largePools d f w)
    (hf : HistBE50.freq w = (fun i => HistBE50.freq f i * d)) :
    (∑ g, iid118 (flags (JSCore.fraction d q)) g * riskMass d f w g) ≤
    (q:ℝ)^2 * ((assignments d f w).card * (loss115 0 q (2*d) n * exp q) *
       (2*exp (-(n:ℝ)*(penalty150 d q/128)))) := by
  refine union_rows hd hz hn hb (flag_law hd hz) (by unfold loss115; positivity) ?_
  intro i j hj
  have hi := row_pos hd hz hn hb i
  have hu := JSTail.class_global hd hz (row_law hd hi hf) (row_floor hd hi hz hp) hj
    (row_size hd hz hn hb i)
  exact (row_bound157 hd hz hi hf _).trans (mul_le_mul_of_nonneg_left hu (by unfold loss115; positivity))

theorem absorb_cost (hd : 0 < d) (hz : coreZone150 d q) :
    ∀ᶠ n : ℕ in atTop, ∀ z : ℕ,
    (q:ℝ)^2 * ((z:ℝ) * (loss115 0 q (2*d) n * exp q) *
       (2*exp (-(n:ℝ)*(penalty150 d q/128)))) ≤
    (z:ℝ) * exp (-(n:ℝ)*(1/256*penalty150 d q)) := by
  let δ := penalty150 d q/256
  have hd' : 0 < δ := div_pos (pen_pos150 hd hz.1 hz.2.1) (by norm_num)
  have ht := (loss_decay115 0 q (2*d) hd').const_mul (2*(q:ℝ)^2 * exp q)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with n hn
  intro z
  have hr : exp (-(n:ℝ)*(penalty150 d q/128)) =
      exp (-(n:ℝ)*δ) * exp (-(n:ℝ)*(1/256*penalty150 d q)) := by
    rw [←exp_add]
    congr 1
    unfold δ
    ring
  rw [hr]
  apply le_trans _ (mul_le_of_le_one_right
    (show 0 ≤ (z:ℝ)*exp (-(n:ℝ)*(1/256*penalty150 d q)) by positivity) hn.le)
  exact le_of_eq (by ring)

theorem iid157 (hd : 0 < d) (hz : coreZone150 d q) : iidRisk (1/256) d q := by
  filter_upwards [(absorb_cost hd hz).filter_mono (evenSizes115.le d),
    (eventually_gt_atTop 0).filter_mono (evenSizes115.le d)] with n hn hn'
  intro m _ f hb w _ hp hf
  exact (finite_risk hd hz hn' hb hp hf).trans (hn _)

/-- Jenssen–Schiller v1, Lemma 24.1. A uniform absolute constant works
for every positive degree and palette in the stated range. -/
theorem saving157 (hd : 0 < d) (hz : coreZone150 d q) : saving150 (1/256) d q :=
  saving_of_iid hd hz (by norm_num) (iid157 hd hz)

end PaperB.Overlap107.Peel
#print axioms PaperB.Overlap107.Peel.finite_risk
#print axioms PaperB.Overlap107.Peel.absorb_cost
#print axioms PaperB.Overlap107.Peel.iid157
#print axioms PaperB.Overlap107.Peel.saving157
