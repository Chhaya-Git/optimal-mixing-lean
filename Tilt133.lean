module
public import Power133
public import Connect133

@[expose] public section

/-! One Fourier summand with a perturbation of the symmetric counts.
The extra phase contributes a quadratic error of order 1/n. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1500000

variable {C : Type} [Fintype C] {d : ℕ}

def tilt133 (N : C → Finset C) (M : ℝ) (μ : marked118 C d → ℝ)
    (t u : reps118 N → ℝ) (n : ℕ) :=
  polynomial119 N (fun p => (μ p:ℂ) * Complex.exp (Complex.I *
    ↑(wave133 N M p (fun b => t b / Real.sqrt (n:ℝ)))))
    (fun b => Complex.exp (↑(u b) * Complex.I))

private theorem phase133 (N : C → Finset C) (u : reps118 N → ℝ) (p : marked118 C d) :
    (∏ b, Complex.exp (↑(u b) * Complex.I) ^ increment118 N p b) =
      Complex.exp (↑(angle119 u p) * Complex.I) := by
  unfold angle119
  rw [Complex.ofReal_sum,sum_mul,Complex.exp_sum]
  refine prod_congr rfl fun e _ => ?_
  rw [←Complex.exp_int_mul]
  congr 1
  push_cast
  ring

theorem tilt_eq133 (N : C → Finset C) (M : ℝ) (μ : marked118 C d → ℝ)
    (t u : reps118 N → ℝ) (n : ℕ) :
    tilt133 N M μ t u n =
      ∑ p, (μ p:ℂ) * Complex.exp
        (↑(angle119 u p + wave133 N M p t / Real.sqrt (n:ℝ)) * Complex.I) := by
  unfold tilt133 polynomial119
  refine sum_congr rfl fun p _ => ?_
  have hw : wave133 N M p (fun b => t b / Real.sqrt (n:ℝ)) =
      wave133 N M p t / Real.sqrt (n:ℝ) := by
    simp only [wave133,div_mul_eq_mul_div,sum_div]
  dsimp only
  rw [phase133,hw,mul_assoc,←Complex.exp_add,Complex.ofReal_add]
  congr 2
  ring

theorem tilt_scaled133 (N : C → Finset C) (M : ℝ) (μ : marked118 C d → ℝ)
    (t v : reps118 N → ℝ) (n : ℕ) :
    tilt133 N M μ t (fun b => v b / Real.sqrt (n:ℝ)) n =
      ∑ p, (μ p:ℂ) * Complex.exp
        (↑((angle119 v p + wave133 N M p t)/Real.sqrt (n:ℝ)) * Complex.I) := by
  rw [tilt_eq133]
  simp only [angle119,div_mul_eq_mul_div,sum_div,add_div]

theorem tilt_damping133 (N : C → Finset C) (M : ℝ) {μ : marked118 C d → ℝ}
    (hm : Law μ) (t u : reps118 N → ℝ) (n : ℕ) :
    ‖tilt133 N M μ t u n‖^2 ≤
      (1 + ‖series118 N μ (fun b => Complex.exp (↑(u b) * Complex.I))‖^2)/2 +
        2*((∑ p : marked118 C d, |wave133 N M p t|) / Real.sqrt (n:ℝ))^2 := by
  have h (p : marked118 C d) :
      |wave133 N M p t / Real.sqrt (n:ℝ)| ≤
        (∑ z : marked118 C d, |wave133 N M z t|) / Real.sqrt (n:ℝ) := by
    rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right (single_le_sum (f := fun z => |wave133 N M z t|)
      (fun _ _ => abs_nonneg _) (mem_univ p)) (Real.sqrt_nonneg _)
  rw [tilt_eq133,angle_eq119]
  simpa only [Complex.ofReal_add] using
    damping133 hm (angle119 u) (fun p => wave133 N M p t / Real.sqrt (n:ℝ)) h

end PaperB.Overlap107
#print axioms PaperB.Overlap107.tilt_eq133
#print axioms PaperB.Overlap107.tilt_scaled133
#print axioms PaperB.Overlap107.tilt_damping133
