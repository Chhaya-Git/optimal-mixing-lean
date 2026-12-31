module
public import Shift133

@[expose] public section

/-! Both parity peaks fit inside the translated fundamental domain.
For an even total port count the two local integrals coincide. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real MeasureTheory
set_option maxHeartbeats 1800000

theorem ball_geometry133 (B : Type) [Fintype B] [Nonempty B] {r : ℝ}
    (hr : 0 < r) (hr' : r < Real.pi/2) :
    Disjoint (Metric.ball (0 : B → ℝ) r) (Metric.ball (fun _ => Real.pi) r) ∧
    Metric.ball 0 r ∪ Metric.ball (fun _ => Real.pi) r ⊆ torus133 B := by
  have h0 (u : B → ℝ) (hu : u ∈ Metric.ball 0 r) (i : B) : |u i| < r := by
    have h := (dist_le_pi_dist u 0 i).trans_lt (Metric.mem_ball.mp hu)
    simpa [Real.dist_eq] using h
  have hπ (u : B → ℝ) (hu : u ∈ Metric.ball (fun _ => Real.pi) r) (i : B) :
      |u i - Real.pi| < r := by
    rw [←Real.dist_eq]
    exact (dist_le_pi_dist u (fun _ => Real.pi) i).trans_lt (Metric.mem_ball.mp hu)
  constructor
  · refine Set.disjoint_left.mpr fun u hu hv => ?_
    obtain ⟨i⟩ := ‹Nonempty B›
    linarith only [hr',(abs_lt.mp (h0 u hu i)).2,(abs_lt.mp (hπ u hv i)).1]
  intro u hu i _
  rcases hu with hu|hu
  · obtain ⟨h1,h2⟩ := abs_lt.mp (h0 u hu i)
    exact ⟨by linarith only [hr',h1],by linarith only [hr,hr',h2]⟩
  obtain ⟨h1,h2⟩ := abs_lt.mp (hπ u hu i)
  exact ⟨by linarith only [hr,hr',h1],by linarith only [hr',h2]⟩

variable {C : Type} [Fintype C] {N : C → Finset C} {F : C → C → ℝ}
  {d : ℕ} {D M : ℝ} {μ : marked118 C d → ℝ}

theorem integrable_tilt133 (N : C → Finset C) (M : ℝ) (μ : marked118 C d → ℝ)
    (t : reps118 N → ℝ) (n : ℕ) :
    IntegrableOn (fun u => tilt133 N M μ t u n ^ n) (torus133 (reps118 N)) := by
  have hc : Continuous (fun u => tilt133 N M μ t u n ^ n) := by
    simp only [tilt_eq133,angle119]
    fun_prop
  let E := Set.pi Set.univ (fun _ : reps118 N => Set.Icc (-(Real.pi/2)) (3*Real.pi/2))
  have he : IsCompact E := isCompact_univ_pi fun _ => isCompact_Icc
  exact (ContinuousOn.integrableOn_compact he hc.continuousOn).mono_set
    (fun _ hu i hi => Set.Ioc_subset_Icc_self (hu i hi))

theorem Model120.split133 [Nonempty (reps118 N)] (H : Model120 N F D M μ)
    {n : ℕ} (he : Even (n*d)) (t : reps118 N → ℝ) {r : ℝ} (hr : 0 < r) (hr' : r < Real.pi/2) :
    (∫ u in torus133 (reps118 N), tilt133 N M μ t u n ^ n) =
      (∫ u in Metric.ball 0 r, tilt133 N M μ t u n ^ n) +
      (∫ u in Metric.ball 0 r, tilt133 N M μ t u n ^ n) +
      (∫ u in torus133 (reps118 N) \ (Metric.ball 0 r ∪ Metric.ball (fun _ => Real.pi) r),
        tilt133 N M μ t u n ^ n) := by
  obtain ⟨hd,hs⟩ := ball_geometry133 (reps118 N) hr hr'
  have hi := integrable_tilt133 N M μ t n
  have h0 := hi.mono_set (Set.Subset.trans Set.subset_union_left hs)
  have hπ := hi.mono_set (Set.Subset.trans Set.subset_union_right hs)
  rw [setIntegral_sdiff (measurableSet_ball.union measurableSet_ball) hi hs,
    setIntegral_union hd measurableSet_ball h0 hπ,H.ball_shift133 he t r]
  abel

end PaperB.Overlap107
#print axioms PaperB.Overlap107.ball_geometry133
#print axioms PaperB.Overlap107.integrable_tilt133
#print axioms PaperB.Overlap107.Model120.split133
