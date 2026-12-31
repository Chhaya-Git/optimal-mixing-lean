module
public import Main139

@[expose] public section

/-! Conversion of the pointwise relative error to the same total variation convention. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {V C : Type} [Fintype V] [Fintype C] {G : Network V} {d : ℕ}

open Results110
def atom139 (s t : G.State C) := @ite ℝ (s = t) (Classical.propDecidable _) 1 0

theorem expansion139 (A : Finset (G.State C)) (s : G.State C) (k : ℕ) :
    G.heat^[k] (flag139 A) s = ∑ t ∈ A, G.heat^[k] (atom139 t) s := by
  induction k generalizing s with
  | zero =>
    simp only [Function.iterate_zero_apply,atom139,flag139]
    by_cases hs : s ∈ A
    · rw [sum_eq_single_of_mem s hs]
      · simp [hs]
      exact fun t _ ht => ite_eq_right ht
    rw [ite_eq_right hs]
    exact (sum_eq_zero fun t ht => ite_eq_right (show t ≠ s from
      fun he => hs (he ▸ ht))).symm
  | succ k ih =>
    simp only [Function.iterate_succ_apply',Network.heat,Network.draw,ih]
    rw [←sum_div,sum_comm (s:=A)]
    simp_rw [←sum_div]
    exact congrArg (fun z : ℝ => z / (Fintype.card V:ℝ)) (sum_congr rfl
      fun i _ => congrArg (fun z : ℝ => z / ((G.legal i s).card:ℝ)) sum_comm)

theorem variation139 {q k : ℕ} {η : ℝ} (he : 0 ≤ η) (h : accuracy G q η k)
    (s : G.State (Fin q)) (A : Finset (G.State (Fin q))) :
    |G.heat^[k] (flag139 A) s - ∑ t ∈ A, G.uniform t| ≤ η := by
  have : Nonempty (G.State (Fin q)) := ⟨s⟩
  rw [expansion139,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ t ∈ A, η * G.uniform t := by
      refine sum_le_sum fun t _ => ?_
      have hp := G.uniform_pos t
      have hh := mul_le_mul_of_nonneg_right (h s t) hp.le
      unfold atom139
      have heq : ∀ z : ℝ, |z / G.uniform t - 1| * G.uniform t = |z-G.uniform t| := by
        intro z
        conv_lhs => rhs; rw [←abs_of_pos hp]
        rw [←abs_mul,sub_mul,div_mul_cancel₀ _ hp.ne',one_mul]
      rw [heq] at hh
      exact hh
    _ ≤ ∑ t : G.State (Fin q), η * G.uniform t :=
      sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun t _ _ => mul_nonneg he (G.uniform_pos t).le)
    _ = η := by rw [←mul_sum,G.uniform_sum,mul_one]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.expansion139
#print axioms PaperB.Overlap107.variation139
