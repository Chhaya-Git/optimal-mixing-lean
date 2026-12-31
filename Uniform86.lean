module
public import Mixed86

@[expose] public section

noncomputable section
namespace PaperB.Draw84
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Uniform trials with blanks agree with the recursion on the
number of required names. -/
theorem mixed_uniform (z x : ℝ) (he : (Fintype.card α : ℝ) * x = z)
    (d : ℕ) (S : Finset α) :
    mixed z (List.replicate d (fun _ : α => x)) S = cover x d S.card := by
  induction d generalizing S with
  | zero => simp [mixed, cover]
  | succ d ih =>
    rw [List.replicate_succ, mixed, ih, ← sum_add_sum_compl S]
    have hin : (∑ i ∈ S, x * mixed z (List.replicate d (fun _ : α => x)) (S.erase i)) =
        (S.card : ℝ) * (x * cover x d (S.card - 1)) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun i hi => by rw [ih, card_erase_of_mem hi]
    have hout : (∑ i ∈ Sᶜ, x * mixed z (List.replicate d (fun _ : α => x)) (S.erase i)) =
        ((Sᶜ : Finset α).card : ℝ) * (x * cover x d S.card) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun i hi => by rw [erase_eq_of_notMem (mem_compl.mp hi), ih]
    rw [hin, hout, card_compl, Nat.cast_sub (card_le_univ S), ← he]
    cases hm : S.card with
    | zero =>
      have hc : cover x d 0 = 1 := by cases d <;> simp [cover]
      simp only [Nat.cast_zero, Nat.zero_sub, hc, cover]
      ring
    | succ m =>
      rw [Nat.succ_sub_one, Nat.cast_succ, cover]
      ring

#print axioms PaperB.Draw84.mixed_uniform
end PaperB.Draw84
