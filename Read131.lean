module
public import Letter131

@[expose] public section

/-! Summing one letter over the empirical population evaluates the corresponding kernel entry. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {K V : Type} [Fintype K] [Fintype V] {q d n : ℕ}

theorem read131 [Nonempty V] (f : V → marked118 (Fin q) d) (a b : Cell q) :
    (∑ v : letter131 V d, if reads131 (f v.1) v.2 a b then (1:ℝ) else 0) =
      (Fintype.card V:ℝ) * kernel131 (singleData115 f) a b := by
  rw [Fintype.sum_prod_type,sum_comm,kernel131,mul_sum]
  refine sum_congr rfl fun u _ => ?_
  have h := empirical_avg115 f (fun w => if reads131 w u a b then (1:ℝ) else 0)
  refine h.trans (congrArg (fun x : ℝ => (Fintype.card V : ℝ) * x) ?_)
  refine sum_congr rfl ?_
  rintro ⟨c,z⟩ _
  simp only [joint_eq115,singleData115,mul_ite,mul_one,mul_zero]

omit [Fintype K] [Fintype V] in
theorem test131 (ρ : Equiv.Perm K) (f : V → marked118 (Fin q) d)
    (x : K → letter131 V d) (z : K → Cell q) :
    (∀ i, reads131 (f (x i).1) (x i).2 (z i) (z (ρ i))) ↔
      z = (fun i => incoming131 f (x i)) ∧ joined131 ρ f x := by
  constructor
  · intro h
    exact ⟨funext fun i => (h i).1.symm,fun i => (h i).2.trans (h (ρ i)).1.symm⟩
  rintro ⟨rfl,h⟩ i
  exact ⟨rfl,h i⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.read131
#print axioms PaperB.Overlap107.test131
