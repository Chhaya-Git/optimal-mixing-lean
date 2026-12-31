module
public import Tilt133
public import Torus133
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section

/-! Translation by the all-π vector preserves the powered, perturbed
integrand whenever the total number of ports is even. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real MeasureTheory
set_option maxHeartbeats 1800000

variable {C : Type} [Fintype C] {N : C → Finset C} {F : C → C → ℝ}
  {d : ℕ} {D M : ℝ} {μ : marked118 C d → ℝ}

theorem Model120.shift133 (H : Model120 N F D M μ) (t u : reps118 N → ℝ) (n : ℕ) :
    tilt133 N M μ t (u + fun _ => Real.pi) n = (-1 : ℂ)^d * tilt133 N M μ t u n := by
  let z := fun b => Complex.exp (↑(u b) * Complex.I)
  have hz (b) : ‖z b‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hz' (b) : ‖(-z) b‖ = 1 := by simp [hz]
  have he : (fun b => Complex.exp (↑((u + (fun _ => Real.pi) : reps118 N → ℝ) b) * Complex.I)) = -z := by
    funext b
    simp only [Pi.add_apply,Complex.ofReal_add,add_mul,Complex.exp_add, Complex.exp_pi_mul_I,
      Pi.neg_apply,mul_neg_one,z]
  unfold tilt133
  rw [he, polynomial119, polynomial119, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rcases (H.law.nn p).eq_or_lt with hp|hp
  · simp [←hp]
  have hf (i) (_ : i ∈ univ) := directed_flip119 H.symm H.loop hz _ _ (H.legal p.1 p.2 hp i)
  rw [word_product118 hz',word_product118 hz,wordPhase118,wordPhase118,
    prod_congr rfl hf,prod_neg,card_univ,Fintype.card_fin]
  ring

theorem Model120.parity133 (H : Model120 N F D M μ) {n : ℕ} (he : Even (n*d))
    (t u : reps118 N → ℝ) :
    tilt133 N M μ t (u + fun _ => Real.pi) n ^ n = tilt133 N M μ t u n ^ n := by
  rw [H.shift133,mul_pow,←pow_mul,mul_comm d n,he.neg_one_pow,one_mul]

theorem Model120.ball_shift133 (H : Model120 N F D M μ) {n : ℕ} (he : Even (n*d))
    (t : reps118 N → ℝ) (r : ℝ) :
    (∫ u in Metric.ball (fun _ => Real.pi) r, tilt133 N M μ t u n ^ n) =
    (∫ u in Metric.ball 0 r, tilt133 N M μ t u n ^ n) := by
  let a : reps118 N → ℝ := fun _ => Real.pi
  rw [←integral_indicator measurableSet_ball,←integral_indicator measurableSet_ball,
    ←integral_add_right_eq_self _ a]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  change (Metric.ball a r).indicator (fun u => tilt133 N M μ t u n ^ n) (u + a) = _
  have hmem : u + a ∈ Metric.ball a r ↔ u ∈ Metric.ball 0 r := by
    simp [Metric.mem_ball,dist_eq_norm]
  by_cases hu : u ∈ Metric.ball 0 r
  · rw [Set.indicator_of_mem (hmem.mpr hu),Set.indicator_of_mem hu]
    exact H.parity133 he t u
  rw [Set.indicator_of_notMem (mt hmem.mp hu),Set.indicator_of_notMem hu]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Model120.shift133
#print axioms PaperB.Overlap107.Model120.parity133
#print axioms PaperB.Overlap107.Model120.ball_shift133
