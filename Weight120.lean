module
public import Entropy120
public import Factorial120

@[expose] public section

/-! The pairing weight for an admissible reversible decoration.
The correction includes empty edge types and costs at most half a
logarithm per undirected type plus a constant. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1800000
variable {C V J : Type} [Fintype C] [Fintype V] [Fintype J]
  {d : ℕ} {N : C → Finset C} {M : ℝ}

theorem weight_pos120 (J : Type) [Fintype J] (N : C → Finset C)
    (f : V → C × (Fin d → C)) : 0 < weight118 J N f := by
  unfold weight118
  have hp : 0 < ∏ b : reps118 N, ((hist115 (ports115 f) b.val).factorial:ℝ) :=
    prod_pos fun b _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
  positivity

theorem weight_log120 [Nonempty V] (e : J × Bool ≃ V × Fin d) (hd : 0 < d)
    (hs : ∀ i j, j ∈ N i ↔ i ∈ N j) (hn : ∀ i, i ∉ N i)
    (f : V → C × (Fin d → C)) (hv : ∀ v i, (f v).2 i ∈ N (f v).1)
    (hr : rev115 f) (hM : 0 < M) :
    log (M ^ Fintype.card J * weight118 J N f) =
      (Fintype.card J:ℝ) * (log M - entropy (emp115 (ports115 f))) +
      (∑ b : reps118 N, corr120 (hist115 (ports115 f) b.val)) -
      log 2/2 + rem120 (Fintype.card J) - rem120 (2*Fintype.card J) := by
  have : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have hj : 0 < Fintype.card J := by
    have h := Fintype.card_pos (α:=V × Fin d)
    rw [half_card120 e] at h
    omega
  rw [log_mul (pow_pos hM _).ne' (weight_pos120 J N f).ne',log_pow,
    weight118,half_card120 e,
    factorial120 hj (fun b : reps118 N => hist115 (ports115 f) b.val)
      (mult120 e hd hs hn f hv hr)]
  linarith only [half_entropy120 e hd hs hn f hv hr]

theorem weight_le120 [Nonempty V] (e : J × Bool ≃ V × Fin d) (hd : 0 < d)
    (hs : ∀ i j, j ∈ N i ↔ i ∈ N j) (hn : ∀ i, i ∉ N i)
    (f : V → C × (Fin d → C)) (hv : ∀ v i, (f v).2 i ∈ N (f v).1)
    (hr : rev115 f) (hM : 0 < M) :
    log (M ^ Fintype.card J * weight118 J N f) ≤
      (Fintype.card V:ℝ) * ((d:ℝ)/2 * (log M - entropy (emp115 (ports115 f)))) +
      (Fintype.card (reps118 N):ℝ) * (log (Fintype.card V:ℝ)/2 + log (d:ℝ)/2 + 1) + 1 := by
  have : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have hcard : (Fintype.card V:ℝ) * d = 2 * (Fintype.card J:ℝ) := by
    have h := half_card120 e
    rw [Fintype.card_prod,Fintype.card_fin] at h
    exact_mod_cast h
  have he (x : ℝ) : (Fintype.card J:ℝ)*x = (Fintype.card V:ℝ) * ((d:ℝ)/2 * x) := by
    linarith only [congrArg (fun z : ℝ => z*x) hcard]
  have hs' := sum_le_sum (s:=univ) fun b : reps118 N => fun _ =>
    corr_le120 Fintype.card_pos (hist_bound115 (ports115 f) b.val)
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_fin,
    Nat.cast_mul,log_mul (by positivity) (by positivity),add_div] at hs'
  rw [weight_log120 e hd hs hn f hv hr hM,he]
  linarith only [hs',rem_interval120 (Fintype.card J) |>.2,
    rem_interval120 (2*Fintype.card J) |>.1,log_nonneg (show (1:ℝ) ≤ 2 by norm_num)]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.weight_pos120
#print axioms PaperB.Overlap107.weight_log120
#print axioms PaperB.Overlap107.weight_le120
