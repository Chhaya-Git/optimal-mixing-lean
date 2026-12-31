module
public import Weight120

@[expose] public section

/-! Expose the power of the vertex count contributed by the pairing ratio. -/
noncomputable section
open scoped Classical Real
namespace PaperB.Overlap107
open Real
set_option maxHeartbeats 1500000
variable {C V J : Type} [Fintype C] [Fintype V] [Fintype J]
  {d : ℕ} {N : C → Finset C} {M : ℝ}

theorem exp_weight120 [Nonempty V] (e : J × Bool ≃ V × Fin d) (hd : 0 < d)
    (hs : ∀ i j, j ∈ N i ↔ i ∈ N j) (hn : ∀ i, i ∉ N i)
    (f : V → C × (Fin d → C)) (hv : ∀ v i, (f v).2 i ∈ N (f v).1)
    (hr : rev115 f) (hM : 0 < M) :
    M ^ Fintype.card J * weight118 J N f ≤
      √(Fintype.card V:ℝ) ^ Fintype.card (reps118 N) *
      exp ((Fintype.card (reps118 N):ℝ) * (log (d:ℝ)/2 + 1) + 1) *
      exp ((Fintype.card V:ℝ) * ((d:ℝ)/2 * (log M - entropy (emp115 (ports115 f))))) := by
  have hp := mul_pos (pow_pos hM (Fintype.card J)) (weight_pos120 J N f)
  apply (log_le_log_iff hp (by positivity)).mp
  rw [log_mul (by positivity) (exp_pos _).ne',log_exp,
    log_mul (by positivity) (exp_pos _).ne',log_exp,log_pow,log_sqrt (by positivity)]
  linarith only [weight_le120 e hd hs hn f hv hr hM]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.exp_weight120
