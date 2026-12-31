module
public import Entries134
public import Rank134

@[expose] public section

/-! The constant mode cancels the parity factor in the weighted return integral. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C V J : Type} [Fintype C] [Fintype V] [Fintype J]
  {d : ℕ} {N : C → Finset C} {F : C → C → ℝ} {D M : ℝ}
  {μ : marked118 C d → ℝ}
open Matrix

def centered134 (N : C → Finset C) (F : C → C → ℝ) :=
  transfer134 N F - uniform134 (oriented134 N)

theorem Model120.size134 (H : Model120 N F D M μ) :
    (Fintype.card (oriented134 N):ℝ) = M := by
  change (Fintype.card (reps118 N ⊕ reps118 N):ℝ) = M
  rw [Fintype.card_sum,Nat.cast_add,←two_mul,H.card132]

theorem Model120.nonempty134 (H : Model120 N F D M μ) : Nonempty (oriented134 N) := by
  apply Fintype.card_pos_iff.mp
  exact Nat.cast_pos.mp (H.size134.trans_gt H.mp)

theorem Model120.center_det134 (H : Model120 N F D M μ) (hp : peaks118 N μ)
    (hd : damped119 N μ) (hs : ∀ i j, F i j = F j i)
    (ht : transfer134 N F * uniform134 (oriented134 N) = uniform134 (oriented134 N)) :
    (constant134 N M μ)^2 * (1 - ((d:ℝ)-1) • centered134 N F).det = 1 := by
  have := H.nonempty134
  have hc : Matrix.of (fun _ _ : oriented134 N => (d:ℝ)/M) =
      (d:ℝ) • uniform134 (oriented134 N) := by
    ext i j
    simp only [uniform134,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul,H.size134,mul_one_div]
  have h := H.den134 hp hd hs
  rw [denominator134,hc,rank134 _ _ ht] at h
  unfold centered134
  linarith only [h]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Model120.size134
#print axioms PaperB.Overlap107.Model120.nonempty134
#print axioms PaperB.Overlap107.Model120.center_det134
