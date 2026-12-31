module
public import Directed134

@[expose] public section

/-! Reversing the row edge of the same-source covariance gives the
transition operator. The constant matrix corrects for centering. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Matrix
set_option maxHeartbeats 1700000

variable {C : Type} [Fintype C]

abbrev oriented134 (N : C → Finset C) := reps118 N ⊕ reps118 N

def transfer134 (N : C → Finset C) (F : C → C → ℝ) :
    Matrix (oriented134 N) (oriented134 N) ℝ :=
  Matrix.of fun i j => if (edge134 N i).2 = (edge134 N j).1 then
    F (edge134 N i).1 (edge134 N j).2 else 0

def denominator134 (N : C → Finset C) (F : C → C → ℝ) (d : ℕ) (M : ℝ) :=
  (1 - ((d:ℝ)-1) • transfer134 N F +
    Matrix.of (fun _ _ : oriented134 N => (d:ℝ)/M)).det

theorem flip_entry134 (N : C → Finset C) (S : Matrix (oriented134 N) (oriented134 N) ℝ)
    (i j : oriented134 N) :
    (flip133 (reps118 N) * S) i j = S i.swap j := by
  cases i <;> simp [flip133,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply]

theorem denominator_eq134 (N : C → Finset C) (F : C → C → ℝ) (d : ℕ) (M : ℝ)
    (S : Matrix (oriented134 N) (oriented134 N) ℝ)
    (hs : ∀ i j, S i j = (if i = j then 1 else 0) +
      ((d:ℝ)-1)*(if (edge134 N i).1 = (edge134 N j).1 then
        F (edge134 N i).2 (edge134 N j).2 else 0) - (d:ℝ)/M) :
    (1 - flip133 (reps118 N) * (S - 1)).det = denominator134 N F d M := by
  have he (i : oriented134 N) : edge134 N i.swap = (edge134 N i).swap := by cases i <;> rfl
  unfold denominator134
  apply congrArg Matrix.det
  ext i j
  rw [Matrix.sub_apply,flip_entry134,Matrix.sub_apply,hs,he,Matrix.add_apply,
    Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,transfer134,Matrix.of_apply,
    Matrix.of_apply]
  simp only [Matrix.one_apply,Prod.fst_swap,Prod.snd_swap]
  ring

end PaperB.Overlap107
#print axioms PaperB.Overlap107.flip_entry134
#print axioms PaperB.Overlap107.denominator_eq134
