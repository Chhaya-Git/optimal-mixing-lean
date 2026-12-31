module
public import Cells125

@[expose] public section

/-! Exact squared error for any predictor constant on a finite selection
of cells and zero outside them. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
variable {Ω I : Type} [Fintype Ω]

theorem atom_sum125 (p : Ω → ℝ) (Y : Ω → I) (S : Finset I) (r : I → ℝ) :
    (∑ w, if Y w ∈ S then p w * r (Y w) else 0) =
      ∑ i ∈ S, atom125 p Y i * r i := by
  simp only [atom125,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  simp [ite_mul]

theorem project125 (p X : Ω → ℝ) (Y : Ω → I) (S : Finset I) (r : I → ℝ) :
    (∑ w, p w * (X w - (if Y w ∈ S then r (Y w) else 0))^2) =
      sq125 p X + ∑ i ∈ S, (atom125 p Y i * (r i)^2 -
        2 * atom125 (shift125 p X) Y i * r i) := by
  simp only [sum_sub_distrib,mul_assoc,←mul_sum]
  rw [←atom_sum125 p Y S (fun i => (r i)^2),←atom_sum125 (shift125 p X) Y S r,
    sq125,mul_sum,←sum_sub_distrib,←sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  by_cases h : Y w ∈ S <;> simp [h,shift125]
  ring

end PaperB.Overlap107
#print axioms PaperB.Overlap107.atom_sum125
#print axioms PaperB.Overlap107.project125
