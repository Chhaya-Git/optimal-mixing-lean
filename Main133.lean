module
public import Two133
public import Factor133
public import Transfer133
public import Rotate133

@[expose] public section

/-! The exact limiting characteristic functions for both weighted signed-return measures. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C V J : Type} [Fintype C] [Fintype V] [Fintype J]
  {d : ℕ} {N : C → Finset C} {F : C → C → ℝ} {D M : ℝ}
  {μ : marked118 C d → ℝ}
open Filter

def target133 (N : C → Finset C) (M : ℝ) (μ : marked118 C d → ℝ) (t : reps118 N → ℝ) :=
  (factor133 N d 1 M:ℂ) * (2 * profile133 N M μ t) /
    (2*Real.pi:ℂ)^Fintype.card (reps118 N)

def characteristicLimit133 (N : C → Finset C) (M : ℝ) (μ : marked118 C d → ℝ) :=
  ∀ t : reps118 N → ℝ, Tendsto (characteristic133 N M μ t) (evenSizes115 d)
    (nhds (target133 N M μ t))

theorem Model120.limit133 (H : Model120 N F D M μ)
    (hp : peaks118 N μ) (hd : damped119 N μ) : characteristicLimit133 N M μ := by
  intro t
  have h := ((H.two_peaks133 hp hd t).const_mul (factor133 N d 1 M:ℂ)).div_const
    ((2*Real.pi:ℂ)^Fintype.card (reps118 N))
  refine h.congr' ?_
  filter_upwards [evenSizes115.room d] with n hn
  rw [characteristic_eq133, factor_eq133 N d n M H.dp (by have := hn.1; omega) H.mp,
    Complex.ofReal_mul,Complex.real_smul]
  ring

theorem Scale.both133 {d q : ℕ} {ℓ r : ℝ} (H : Scale d q ℓ r) :
    characteristicLimit133 oneN117 (mOne117 q) (oneμ118 d q) ∧
    characteristicLimit133 twoN117 (mTwo117 q) (twoμ118 d q) := by
  have hq := H.params117.1
  have hd : q ≤ d := by exact_mod_cast (show (q:ℝ) ≤ d by linarith only [H.dp,H.qp])
  exact ⟨H.one_model120.limit133 (one_peaks118 hq hd) (one_damped119 hq hd),
    H.two_model120.limit133 (two_peaks118 hq hd) (two_damped119 hq hd)⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Model120.limit133
#print axioms PaperB.Overlap107.Scale.both133
