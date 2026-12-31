module
public import Read131

@[expose] public section

/-! Expanding the kernel product counts all compatible assignments with repeated vertices allowed. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {K V : Type} [Fintype K] [Fintype V] {q d n : ℕ}

theorem relax131 [Nonempty V] (ρ : Equiv.Perm K) (f : V → marked118 (Fin q) d) :
    (relaxed131 ρ f : ℝ) = (Fintype.card V:ℝ)^(Fintype.card K) *
      polynomial131 ρ (singleData115 f) := by
  let F := fun (z : K → Cell q) (i : K) (v : letter131 V d) =>
    if reads131 (f v.1) v.2 (z i) (z (ρ i)) then (1:ℝ) else 0
  have he (z : K → Cell q) :
      (Fintype.card V:ℝ)^(Fintype.card K) *
        (∏ i, kernel131 (singleData115 f) (z i) (z (ρ i))) =
      ∑ x : K → letter131 V d, ∏ i, F z i (x i) := by
    rw [← Fintype.prod_sum (F z)]
    have hc : (Fintype.card V:ℝ)^(Fintype.card K) =
        ∏ _i : K, (Fintype.card V:ℝ) := by simp
    rw [hc,←prod_mul_distrib]
    exact prod_congr rfl fun i _ => (read131 f _ _).symm
  rw [polynomial131,mul_sum]
  simp_rw [he]
  rw [sum_comm,relaxed131,←sum_boole]
  refine sum_congr rfl fun x _ => ?_
  simp only [F,Fintype.prod_ite_zero,prod_const_one,test131]
  by_cases hx : joined131 ρ f x <;> simp [hx]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.relax131
