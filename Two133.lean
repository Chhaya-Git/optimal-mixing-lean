module
public import Inner133
public import Peak133
public import Split133
public import Far133

@[expose] public section

/-! Two equal peaks account for the full limiting integral along admissible sizes. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C V J : Type} [Fintype C] [Fintype V] [Fintype J]
  {d : ℕ} {N : C → Finset C} {F : C → C → ℝ} {D M : ℝ}
  {μ : marked118 C d → ℝ}
open Filter MeasureTheory

theorem Model120.two_peaks133 (H : Model120 N F D M μ)
    (hp : peaks118 N μ) (hd : damped119 N μ) (t : reps118 N → ℝ) :
    Tendsto (fun n : ℕ => (√(n:ℝ)^Fintype.card (reps118 N)) •
      (∫ u in torus133 (reps118 N), tilt133 N M μ t u n ^ n)) (evenSizes115 d)
      (nhds (2 * profile133 N M μ t)) := by
  have hcard : 0 < (Fintype.card (reps118 N):ℝ) := by linarith only [H.card132,H.mp]
  have : Nonempty (reps118 N) := Fintype.card_pos_iff.mp (Nat.cast_pos.mp hcard)
  obtain ⟨r,hr,hr',h⟩ := H.center133 hd
  have ha := ((h t).add (h t)).add (far_limit133 M H.law hp hr t)
  rw [add_zero,←two_mul] at ha
  refine (ha.mono_left (evenSizes115.le d)).congr' ?_
  filter_upwards [even_eventually125 d] with n hn
  rw [H.split133 hn t hr hr',smul_add,smul_add]
  rfl

def transform133 (V : Type) [Fintype V] (N : C → Finset C) (M : ℝ) (μ : marked118 C d → ℝ)
    (t : reps118 N → ℝ) :=
  ∑ f : V → marked118 C d, if returns118 N f then
    (iid118 μ f:ℂ) * Complex.exp (Complex.I * ↑(∑ b, t b * sym133 N M f b)) else 0

def characteristic133 (N : C → Finset C) (M : ℝ) (μ : marked118 C d → ℝ)
    (t : reps118 N → ℝ) (n : ℕ) :=
  (factor133 N d n M:ℂ) * transform133 (Fin n) N M μ t

theorem characteristic_eq133 (N : C → Finset C) (M : ℝ) (μ : marked118 C d → ℝ)
    (t : reps118 N → ℝ) (n : ℕ) :
    characteristic133 N M μ t n = (factor133 N d n M:ℂ) *
      ((∫ u in torus133 (reps118 N), tilt133 N M μ t u n ^ n) /
        (2*Real.pi:ℂ)^Fintype.card (reps118 N)) := by
  have h := joint_torus133 (Fin n) N M μ t
  rw [Fintype.card_fin] at h
  exact congrArg (fun z : ℂ => (factor133 N d n M:ℂ) * z) h

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Model120.two_peaks133
#print axioms PaperB.Overlap107.characteristic_eq133
