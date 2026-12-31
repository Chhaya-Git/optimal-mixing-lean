module
public import Tilt133
public import FiniteCLT133

@[expose] public section

/-! The central peak converges pointwise, with a Gaussian majorant at every sample size. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C V J : Type} [Fintype C] [Fintype V] [Fintype J]
  {d : ℕ} {N : C → Finset C} {F : C → C → ℝ} {D M : ℝ}
  {μ : marked118 C d → ℝ}
open Filter

def variance133 (N : C → Finset C) (M : ℝ) (μ : marked118 C d → ℝ)
    (t v : reps118 N → ℝ) :=
  ∑ p, μ p * (angle119 v p + wave133 N M p t)^2

def cost133 (N : C → Finset C) (M : ℝ) (d : ℕ) (t : reps118 N → ℝ) :=
  (∑ p : marked118 C d, |wave133 N M p t|)^2

def scale133 {B : Type} (n : ℕ) (v : B → ℝ) := (√(n:ℝ))⁻¹ • v

theorem Model120.point133 (H : Model120 N F D M μ) (t v : reps118 N → ℝ) :
    Tendsto (fun n => tilt133 N M μ t (scale133 n v) n ^ n) atTop
      (nhds (Complex.exp (↑(-variance133 N M μ t v/2) : ℂ))) := by
  have he (n : ℕ) : scale133 n v = (fun b => v b / √(n:ℝ)) := by
    ext b
    simp only [scale133,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]
  simp_rw [he,tilt_scaled133]
  exact finite_clt133 H.law _ (H.phase_mean133 v t)

theorem norm_scale133 {B : Type} [Fintype B] (n : ℕ) (v : B → ℝ) :
    ‖scale133 n v‖ = ‖v‖ / √(n:ℝ) := by
  rw [scale133,norm_smul,norm_inv,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),div_eq_inv_mul]

theorem Model120.peak133 (H : Model120 N F D M μ) (hd : damped119 N μ) :
    ∃ c r : ℝ, 0 < c ∧ 0 < r ∧ r < Real.pi/2 ∧
      ∀ (t v : reps118 N → ℝ) (n : ℕ), 0 < n → ‖scale133 n v‖ ≤ r →
        ‖tilt133 N M μ t (scale133 n v) n ^ n‖ ≤ exp (cost133 N M d t - c*‖v‖^2) := by
  obtain ⟨c,r,hc,hr,hu⟩ := hd
  let R := min (min (Real.pi/4) r) (√(1/c))
  have hp := Real.pi_pos
  refine ⟨c/8,R,by positivity,by unfold R; positivity,?_,?_⟩
  · have hi : R ≤ Real.pi/4 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  intro t v n hn h
  have hs := hu μ H.law (fun p => by linarith [H.law.nn p]) (scale133 n v)
    (h.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hq : c*‖scale133 n v‖^2 ≤ 1 := by
    rw [mul_comm,←le_div_iff₀ hc]
    exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mp (h.trans (min_le_right _ _))
  rw [norm_pow]
  refine (near_power133 hn (norm_nonneg _) (tilt_damping133 N M H.law t _ n)
    (norm_nonneg _) hs hc hq).trans_eq ?_
  rw [norm_scale133,div_pow,Real.sq_sqrt (Nat.cast_nonneg _),cost133]
  congr 2
  field_simp

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Model120.point133
#print axioms PaperB.Overlap107.norm_scale133
#print axioms PaperB.Overlap107.Model120.peak133
