module
public import Exponent120
public import ExpWeight120

@[expose] public section

/-! Pointwise tilted comparison at a selected test in the finite cover. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C V J : Type} [Fintype C] [Fintype V] [Fintype J]
  {N : C → Finset C} {F u x : C → C → ℝ} {d : ℕ}
  {M D R : ℝ} {μ : marked118 C d → ℝ}
variable [Nonempty V]

def prefactor120 (N : C → Finset C) (d : ℕ) :=
  exp ((Fintype.card (reps118 N):ℝ) * (log (d:ℝ)/2 + 1) + 1)

def decay120 (n : ℕ) (M R : ℝ) := exp (-((n:ℝ)*R^2*(M/20)))

theorem Model120.point (H : Model120 N F D M μ) (e : J × Bool ≃ V × Fin d)
    (hu : allowed120 N u) (hR : 0 < R) (hr : 2*R ≤ radius117 d M)
    (f : V → marked118 C d) (hv : ∀ v i, (f v).2 i ∈ N (f v).1) (hf : rev115 f)
    (hc : close117 N M (centre115 f) (words115 f) (2*R))
    (ht : cost120 N F d M u (normal120 N (shift117 M (centre115 f) (words115 f)) R)
      < -(M/20)) :
    iid118 μ f * (M^Fintype.card J * weight118 J N f) ≤
      prefactor120 N d * decay120 (Fintype.card V) M R *
      (√(Fintype.card V:ℝ) ^ Fintype.card (reps118 N) *
        iid118 (tilt119 μ (Y120 d M R u)) f) := by
  have hw := exp_weight120 e H.dp H.symm H.loop f hv hf H.mp
  have hp := exp_le_exp.mpr (H.exponent hu hR hr f hv hc ht)
  rw [exp_add] at hp
  have h0 := (iid_law118 (tilted119 H.law (Y120 d M R u)).1).nn f
  have hz := mul_le_mul_of_nonneg_left hw ((iid_law118 H.law).nn f)
  refine hz.trans ?_
  rw [iid_tilt120 H.law (Y120 d M R u)]
  unfold prefactor120 decay120
  convert mul_le_mul_of_nonneg_right hp (show 0 ≤
      exp ((Fintype.card (reps118 N):ℝ) * (log (d:ℝ)/2 + 1) + 1) *
      (√(Fintype.card V:ℝ) ^ Fintype.card (reps118 N) *
        iid118 (tilt119 μ (Y120 d M R u)) f) by positivity) using 1 <;> ring

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Model120.point
