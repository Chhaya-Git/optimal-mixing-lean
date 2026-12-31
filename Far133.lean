module
public import Away133
public import Local133
public import Torus133

@[expose] public section

/-! The Fourier integral outside both fixed-radius balls has a
geometric upper bound, even with the symmetric perturbation. -/
noncomputable section
open scoped Classical ENNReal
namespace PaperB.Overlap107
open Real Filter MeasureTheory
set_option maxHeartbeats 1800000

def far133 (B : Type) [Fintype B] (r : ℝ) :=
  torus133 B \ (Metric.ball 0 r ∪ Metric.ball (fun _ => Real.pi) r)

variable {C : Type} [Fintype C] {d : ℕ} {N : C → Finset C} {μ : marked118 C d → ℝ}

theorem far_limit133 (M : ℝ) (hm : Law μ) (hp : peaks118 N μ) {r : ℝ} (hr : 0 < r)
    (t : reps118 N → ℝ) :
    Tendsto (fun n : ℕ => (√(n:ℝ)^Fintype.card (reps118 N)) •
      (∫ u in far133 (reps118 N) r, tilt133 N M μ t u n ^ n)) atTop (nhds 0) := by
  let S := far133 (reps118 N) r
  let D := Set.pi Set.univ (fun _ : reps118 N => Set.Icc (-(π/2)) (3*π/2))
  have hD : IsCompact D := isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : S ⊆ D := fun _ hu b hb => Set.Ioc_subset_Icc_self (hu.1 b hb)
  have hvol : volume S < ∞ :=
    (measure_mono hsub).trans_lt (hD.measure_lt_top (μ := volume))
  obtain ⟨ρ,hρ,hρ',hb⟩ := away133 hp hr
  let a := exp (-(1-ρ^2)/4)
  have ha : a < 1 := by
    unfold a
    rw [exp_lt_one_iff]
    linarith only [mul_lt_mul_of_pos_right hρ' (add_pos_of_nonneg_of_pos hρ zero_lt_one)]
  have hbound (n : ℕ) (hn : 0 < n) (u : reps118 N → ℝ) (hu : u ∈ S) :
      ‖tilt133 N M μ t u n ^ n‖ ≤ exp (cost133 N M d t) * a^n := by
    have hsep := hu.2
    simp only [Set.mem_union,Metric.mem_ball,dist_eq_norm,sub_zero,not_or,not_lt] at hsep
    have hh := hb u (fun b => hsub hu b (Set.mem_univ _)) hsep.1 hsep.2
    rw [norm_pow]
    refine (power133 hn (norm_nonneg _) (tilt_damping133 N M hm t u n)).trans ?_
    unfold a cost133
    rw [←exp_nat_mul,←exp_add,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hh 2)
      (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]
  have hl := (away_decay119 (Fintype.card (reps118 N)) (show 0 ≤ a from (exp_pos _).le)
    ha).mul_const (exp (cost133 N M d t) * volume.real S)
  rw [zero_mul] at hl
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (norm_setIntegral_le_of_norm_le_const hvol
    (hbound n hn)) (by positivity : 0 ≤ √(n:ℝ)^Fintype.card (reps118 N))).trans_eq ?_
  ring

end PaperB.Overlap107
#print axioms PaperB.Overlap107.far_limit133
