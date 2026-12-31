module
public import Change133

@[expose] public section

/-! Dominated convergence at the central peak after rescaling the integration variable. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C V J : Type} [Fintype C] [Fintype V] [Fintype J]
  {d : ℕ} {N : C → Finset C} {F : C → C → ℝ} {D M : ℝ}
  {μ : marked118 C d → ℝ}
open Filter MeasureTheory

def profile133 (N : C → Finset C) (M : ℝ) (μ : marked118 C d → ℝ) (t : reps118 N → ℝ) :=
  ∫ v, Complex.exp (↑(-variance133 N M μ t v/2) : ℂ)

theorem Model120.center133 (H : Model120 N F D M μ) (hd : damped119 N μ) :
    ∃ r : ℝ, 0 < r ∧ r < Real.pi/2 ∧ ∀ t : reps118 N → ℝ,
      Tendsto (fun n : ℕ => (√(n:ℝ)^Fintype.card (reps118 N)) •
        (∫ u in Metric.ball 0 r, tilt133 N M μ t u n ^ n)) atTop
        (nhds (profile133 N M μ t)) := by
  obtain ⟨c,r,hc,hr,hr',h⟩ := H.peak133 hd
  refine ⟨r,hr,hr',?_⟩
  intro t
  let f (n : ℕ) (u : reps118 N → ℝ) := tilt133 N M μ t u n ^ n
  let g (n : ℕ) (v : reps118 N → ℝ) :=
    (Metric.ball 0 r).indicator (f n) (scale133 n v)
  have he (n : ℕ) : (∫ v, g n v) = (√(n:ℝ)^Fintype.card (reps118 N)) •
        (∫ u in Metric.ball 0 r, tilt133 N M μ t u n ^ n) :=
    scale_integral133 (f n) r n
  simp_rw [←he]
  unfold profile133
  refine tendsto_integral_filter_of_dominated_convergence (F:=g)
    (fun v => exp (cost133 N M d t - c*‖v‖^2)) ?_ ?_
    (integrable133 _ hc _) ?_
  · refine Eventually.of_forall fun n => ?_
    have hsc : Continuous (scale133 (B:=reps118 N) n) := by unfold scale133; fun_prop
    have hgm : g n = ((scale133 n) ⁻¹' Metric.ball 0 r).indicator (f n ∘ scale133 n) :=
      funext fun _ => (Set.indicator_comp_right _).symm
    rw [hgm]
    exact ((continuous_tilt133 N M μ t n).comp hsc).aestronglyMeasurable.indicator
      (measurableSet_ball.preimage hsc.measurable)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    refine Eventually.of_forall fun v => ?_
    unfold g
    by_cases hv : scale133 n v ∈ Metric.ball 0 r
    · rw [Set.indicator_of_mem hv]
      rw [Metric.mem_ball,dist_zero_right] at hv
      exact h t v n hn hv.le
    rw [Set.indicator_of_notMem hv,norm_zero]
    exact (exp_pos _).le
  refine Eventually.of_forall fun v => ?_
  have hs : Tendsto (fun n : ℕ => ‖scale133 n v‖) atTop (nhds 0) := by
    simp_rw [norm_scale133]
    exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine (H.point133 t v).congr' ?_
  filter_upwards [hs.eventually (gt_mem_nhds hr)] with n hn
  have hv : scale133 n v ∈ Metric.ball 0 r := by rw [Metric.mem_ball,dist_zero_right]; exact hn
  exact (Set.indicator_of_mem hv (f n)).symm

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Model120.center133
