module
public import Main120

@[expose] public section

/-! Weighted contribution below an arbitrary edge radius and its exact increment under doubling. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C V J : Type} [Fintype C] [Fintype V] [Fintype J]
  {N : C → Finset C} {F u x : C → C → ℝ} {d : ℕ}
  {M D R : ℝ} {μ : marked118 C d → ℝ}

def ball121 (V J : Type) [Fintype V] [Fintype J] (N : C → Finset C)
    (M R : ℝ) (μ : marked118 C d → ℝ) :=
  ∑ f : V → marked118 C d, if returns118 N f ∧
      close117 N M (centre115 f) (words115 f) R then
    iid118 μ f * (M^Fintype.card J * weight118 J N f) else 0

theorem ball_mono121 (V J : Type) [Fintype V] [Fintype J] (hm : Law μ) (hM : 0 < M)
    {L : ℝ} (h : R ≤ L) :
    ball121 V J N M R μ ≤ ball121 V J N M L μ := by
  unfold ball121
  refine sum_le_sum fun f _ => ?_
  split
  · rename_i hf
    rw [ite_eq_left (show returns118 N f ∧ close117 N M (centre115 f) (words115 f) L
      from ⟨hf.1,fun i j hj => (hf.2 i j hj).trans_le h⟩)]
  exact ite_nonneg (mul_nonneg ((iid_law118 hm).nn f)
    (mul_pos (pow_pos hM _) (weight_pos120 J N f)).le) le_rfl

theorem double121 (V J : Type) [Fintype V] [Fintype J] (N : C → Finset C)
    (M : ℝ) (μ : marked118 C d → ℝ) (hR : 0 ≤ R) :
    ball121 V J N M (2*R) μ = ball121 V J N M R μ + shellMean120 V J N M R μ := by
  unfold ball121 shellMean120 annulus120
  rw [←sum_add_distrib]
  refine sum_congr rfl fun f _ => ?_
  by_cases hf : close117 N M (centre115 f) (words115 f) R
  · have hg : close117 N M (centre115 f) (words115 f) (2*R) :=
      fun i j hj => (hf i j hj).trans_le (by linarith only [hR])
    simp [hg,hf]
  simp [hf]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.ball_mono121
#print axioms PaperB.Overlap107.double121
