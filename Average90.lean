module
public import Classes89

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Penalty87
open Finset
variable {E P I : Type*}

/-- Average over permutations preserving a set of deals. The other
payoff R must be unchanged under these permutations. -/
theorem average_one [Fintype P] [Nonempty P]
    (Z : Finset E) (σ : P → Equiv.Perm E) (S R : E → ℝ) (a : ℝ)
    (hz : ∀ p e, σ p e ∈ Z ↔ e ∈ Z)
    (hr : ∀ p e, R (σ p e) = R e)
    (ha : ∀ e ∈ Z, (∑ p, S (σ p e)) / Fintype.card P = a) :
    ∑ e ∈ Z, S e * R e = a * ∑ e ∈ Z, R e := by
  have he (p : P) : ∑ e ∈ Z, S (σ p e) * R e = ∑ e ∈ Z, S e * R e := by
    refine sum_bij' (fun e _ => σ p e) (fun e _ => (σ p).symm e)
      (fun e h => (hz p e).mpr h) ?_ (fun _ _ => (σ p).symm_apply_apply _)
      (fun _ _ => (σ p).apply_symm_apply _) (fun e _ => by rw [hr])
    intro e h
    exact (hz p _).mp (by simpa)
  have hn : (Fintype.card P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc
    _ = (∑ p : P, ∑ e ∈ Z, S (σ p e) * R e) / Fintype.card P := by
      simp only [he, sum_const, card_univ, nsmul_eq_mul]
      field_simp
    _ = _ := by
      rw [sum_comm,sum_div,mul_sum]
      apply sum_congr rfl
      intro e eh
      rw [← sum_mul,mul_div_right_comm,ha e eh]

theorem average_product (Z : Finset E) (J : Finset I) (S : I → E → ℝ) (a : I → ℝ)
    (step : ∀ i ∈ J, ∀ U : Finset I, U ⊆ J → i ∉ U →
      (∑ e ∈ Z, S i e * ∏ j ∈ U, S j e) = a i * ∑ e ∈ Z, ∏ j ∈ U, S j e) :
    (∑ e ∈ Z, ∏ i ∈ J, S i e) = Z.card * ∏ i ∈ J, a i := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert i J hi ih =>
    simp only [prod_insert hi]
    rw [step i (mem_insert_self _ _) J (subset_insert _ _) hi]
    have hj := ih (fun j hj U h hj' => step j (mem_insert_of_mem hj) U
      (h.trans (subset_insert _ _)) hj')
    rw [hj]
    ring

end PaperB.Penalty87
#print axioms PaperB.Penalty87.average_one
#print axioms PaperB.Penalty87.average_product
