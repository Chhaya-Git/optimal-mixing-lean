module
public import Deal145

@[expose] public section

/-! Average the next failure event over the permutations of the still
unseen stubs. Only the previous history needs to be invariant. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset SlotsBF50
set_option maxHeartbeats 1500000
variable {n d m : ℕ}

theorem average_on145 {p : ℝ} (v : Fin n) (A B : Deals (Fin n) d m → Prop)
    (ha : ∀ e (σ : Equiv.Perm (Unseen145 v d)), A (shift145 e σ) ↔ A e)
    (hb : ∀ e : Deals (Fin n) d m, A e →
      ((univ.filter (fun σ : Equiv.Perm (Unseen145 v d) => B (shift145 e σ))).card:ℝ) /
        Fintype.card (Equiv.Perm (Unseen145 v d)) ≤ p) :
    SlotsBF50.prob (fun e => A e ∧ B e) ≤ p * SlotsBF50.prob A := by
  let D := Deals (Fin n) d m
  let U := Equiv.Perm (Unseen145 v d)
  let N : ℝ := Fintype.card U
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let F (e : D) (σ : U) : ℝ := if A e ∧ B (shift145 e σ) then 1 else 0
  have row (e : D) : (∑ σ, F e σ) / N ≤ p * (if A e then 1 else 0) := by
    by_cases h : A e
    · simp only [F,h,true_and,ite_true,sum_boole,mul_one]
      exact hb e h
    simp [F,h]
  have col (σ : U) : (∑ e, F e σ) = ∑ e : D, (if A e ∧ B e then (1:ℝ) else 0) := by
    let τ : Equiv.Perm D :=
      Equiv.equivCongr (Equiv.refl _) (Equiv.Perm.ofSubtype σ).symm
    refine Fintype.sum_equiv τ _ _ (fun e => ?_)
    change F e σ = if A (shift145 e σ) ∧ B (shift145 e σ) then 1 else 0
    simp only [F,ha]
  have hh := sum_le_sum (s := univ) fun e _ => row e
  rw [←sum_div,sum_comm,←mul_sum] at hh
  simp only [col,sum_const,card_univ,nsmul_eq_mul] at hh
  rw [mul_div_cancel_left₀ _ hn.ne'] at hh
  unfold SlotsBF50.prob
  rw [←mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  simp only [sum_boole] at hh
  convert hh using 1 <;> congr 3 <;> ext <;> simp

theorem average145 {p : ℝ} (_hp : 0 ≤ p) (v : Fin n) (A B : Deals (Fin n) d m → Prop)
    (ha : ∀ e (σ : Equiv.Perm (Unseen145 v d)), A (shift145 e σ) ↔ A e)
    (hb : ∀ e : Deals (Fin n) d m,
      ((univ.filter (fun σ : Equiv.Perm (Unseen145 v d) => B (shift145 e σ))).card:ℝ) /
        Fintype.card (Equiv.Perm (Unseen145 v d)) ≤ p) :
    SlotsBF50.prob (fun e => A e ∧ B e) ≤ p * SlotsBF50.prob A :=
  average_on145 v A B ha fun e _ => hb e

end PaperB.Overlap107
#print axioms PaperB.Overlap107.average_on145
#print axioms PaperB.Overlap107.average145
