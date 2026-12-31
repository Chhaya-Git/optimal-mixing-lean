module
public import JSGroup

@[expose] public section

/-! Sum a risk estimate over equal fibres. No independence assumption is needed. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107.Peel
open Finset
set_option maxHeartbeats 900000

variable {X I : Type} [DecidableEq I] {A : Finset X} {L : Finset I}
    {g : X → I} {P : X → Prop} {N : ℕ} {B : I → ℕ}

theorem grouped_count (h : Fair A L g)
    (H : ∀ i ∈ L, ((A.filter fun x => g x = i).filter P).card * N ≤
      B i * (A.filter fun x => g x = i).card) :
    (A.filter P).card * (L.card * N) ≤ (∑ i ∈ L, B i) * A.card := by
  have cut : ∑ i ∈ L, ((A.filter fun x => g x = i).filter P).card = (A.filter P).card := by
    have eq (i : I) : (A.filter (fun x => g x = i)).filter P =
        (A.filter P).filter fun x => g x = i := by
      simp only [filter_filter, and_comm]
    simp_rw [eq]
    refine (sum_card_fiberwise_eq_card_filter (A.filter P) L g).trans (congrArg card (filter_true_of_mem ?_))
    exact fun a ha => h.1 a (mem_filter.mp ha).1
  rw [←cut,sum_mul,sum_mul]
  apply sum_le_sum
  intro i hi
  have hh := Nat.mul_le_mul_left L.card (H i hi)
  rwa [mul_left_comm L.card,mul_left_comm L.card (B i),h.size hi] at hh

theorem grouped_risk {ε : ℝ} (h : Fair A L g) (hn : 0 < N)
    (H : ∀ i ∈ L, ((A.filter fun x => g x = i).filter P).card * N ≤
      B i * (A.filter fun x => g x = i).card)
    (hr : (↑(∑ i ∈ L, B i):ℝ) ≤ (L.card:ℝ) * N * ε) :
    ((A.filter P).card : ℝ) ≤ A.card * ε := by
  rcases A.eq_empty_or_nonempty with he|he
  · simp [he]
  obtain ⟨x,hx⟩ := he
  have hl : 0 < L.card := card_pos.mpr ⟨g x,h.1 x hx⟩
  have hh := Nat.cast_le (α:=ℝ) |>.mpr (grouped_count h H)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul] at hh
  apply le_of_mul_le_mul_right _ (show 0 < (L.card:ℝ)*N by positivity)
  refine (hh.trans (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _))).trans_eq ?_
  ring

end PaperB.Overlap107.Peel
#print axioms PaperB.Overlap107.Peel.grouped_risk
