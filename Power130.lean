module
public import Main126

@[expose] public section

/-! A single order of univariate factorial moments controls the third
moment of any specified mixed factorial monomial. -/
noncomputable section
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1200000

theorem power130 {k : ℕ} (r : Fin k → ℕ) :
    ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ y : Fin k → ℕ,
      (∏ i, ((y i).descFactorial (r i) : ℝ))^3 ≤
        C * (1 + ∑ i, ((y i).descFactorial m : ℝ)) := by
  let m := (∑ i, r i) * 3
  let c := (2*m)^m + 2^m
  refine ⟨m,c,Nat.cast_nonneg _,?_⟩
  intro y
  suffices h : (∏ i, (y i).descFactorial (r i))^3 ≤
      c * (1 + ∑ i, (y i).descFactorial m) by exact_mod_cast h
  have bound (b : ℕ) (hb : ∀ i, y i ≤ b) :
      (∏ i, (y i).descFactorial (r i))^3 ≤ b^m := by
    unfold m
    rw [pow_mul,←prod_pow_eq_pow_sum]
    exact Nat.pow_le_pow_left (prod_le_prod fun i _ =>
      (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (hb i) _)) _
  by_cases hs : ∀ i, y i ≤ 2*m
  · exact (bound _ hs).trans ((Nat.le_add_right _ _).trans
      (Nat.le_mul_of_pos_right c (by omega)))
  obtain ⟨i,hi⟩ := not_forall.mp hs
  obtain ⟨j,hj,hm⟩ := exists_max_image univ y ⟨i,mem_univ _⟩
  have hbig : 2*m < y j := (lt_of_not_ge hi).trans_le (hm i (mem_univ i))
  calc
    _ ≤ (y j)^m := bound _ (fun i => hm i (mem_univ i))
    _ ≤ (2*(y j+1-m))^m := Nat.pow_le_pow_left (by omega) _
    _ = 2^m * (y j+1-m)^m := mul_pow _ _ _
    _ ≤ c * (1 + ∑ i, (y i).descFactorial m) := by
      refine Nat.mul_le_mul (Nat.le_add_left _ _) ((Nat.pow_sub_le_descFactorial _ _).trans ?_)
      exact (single_le_sum (f := fun i => (y i).descFactorial m)
        (fun i _ => Nat.zero_le _) hj).trans (Nat.le_add_left _ _)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.power130
