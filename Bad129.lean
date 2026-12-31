module
public import Cert129
public import Weighted129
public import Sum129

@[expose] public section

/-! Every overlap class is negligible for laws with the prescribed-pair bound. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter
variable {B : Type} [Fintype B] {d : ℕ}

theorem bad_limit129 (j : B → ℕ) (P : ∀ n, space125 d n → ℝ)
    (hP : ∀ n σ, 0 ≤ P n σ) (hp : sparse129 d P) (hd : 0 < d) (v : ℕ) :
    Tendsto (fun n => ∑ σ, P n σ * (bad129 j d v n σ : ℝ))
      (evenSizes115 d) (nhds 0) := by
  have h := weighted129 P hP hp hd (candidates129 j d v)
    (fun _ _ hx => (mem_filter.mp hx).2.1) (prescribed129 j d v)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h ?_ ?_
  · exact fun n => sum_nonneg fun σ _ => mul_nonneg (hP n σ) (Nat.cast_nonneg _)
  exact fun n => sum_le_sum fun σ _ =>
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (bound129 j d v n σ)) (hP n σ)

theorem uniform_sparse129 (d : ℕ) : sparse129 d (pairLaw125 d) := by
  intro v
  refine ⟨1,Eventually.of_forall fun n h t => ?_⟩
  rw [one_mul]
  apply le_of_eq
  simp only [pairLaw125,uniformWeight125,←mul_sum]
  rw [sum_boole,mul_comm,mul_one_div,←force128 (deal125 h) t]
  congr 3
  all_goals try exact Subsingleton.elim _ _
  ext σ
  simp

end PaperB.Overlap107
#print axioms PaperB.Overlap107.bad_limit129
#print axioms PaperB.Overlap107.uniform_sparse129
