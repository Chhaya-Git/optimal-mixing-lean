module
public import Pascal126

@[expose] public section

/-! Fixing one further coordinate converts its falling factorial into a
point indicator and its power on the limit side into a Poisson atom. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1500000

variable {I : Type} [Fintype I] [DecidableEq I]

def pin126 (S : Finset I) (x y : I → ℕ) (j : I) : ℝ :=
  if j ∈ S then (if y j = x j then (1:ℝ) else 0) else (y j).descFactorial (x j)

def target126 (S : Finset I) (a : I → ℝ) (x : I → ℕ) (j : I) : ℝ :=
  if j ∈ S then pois125 (a j) (x j) else (a j)^(x j)

omit [Fintype I] in
theorem pin_nn126 (S : Finset I) (x y : I → ℕ) (j : I) : 0 ≤ pin126 S x y j :=
  ite_nonneg (ite_nonneg zero_le_one le_rfl) (Nat.cast_nonneg _)

theorem pin_update126 (S : Finset I) {i : I} (hi : i ∉ S) (x y : I → ℕ) (m : ℕ) :
    (∏ j, pin126 S (Function.update x i m) y j) =
      (∏ j ∈ univ.erase i, pin126 S x y j) * (y i).descFactorial m := by
  rw [←prod_erase_mul _ _ (mem_univ i)]
  refine congrArg₂ (· * ·) (prod_congr rfl fun j hj => ?_) ?_
  · simp only [pin126,Function.update_of_ne (mem_erase.mp hj).1]
  simp [pin126,hi]

theorem pin_insert126 (S : Finset I) {i : I} (_hi : i ∉ S) (x y : I → ℕ) :
    (∏ j, pin126 (insert i S) x y j) =
      (∏ j ∈ univ.erase i, pin126 S x y j) * (if y i = x i then (1:ℝ) else 0) := by
  rw [←prod_erase_mul _ _ (mem_univ i)]
  refine congrArg₂ (· * ·) (prod_congr rfl fun j hj => ?_) ?_
  · simp [pin126,(mem_erase.mp hj).1]
  simp [pin126]

theorem target_update126 (S : Finset I) {i : I} (hi : i ∉ S) (a : I → ℝ) (x : I → ℕ) (m : ℕ) :
    (∏ j, target126 S a (Function.update x i m) j) =
      (∏ j ∈ univ.erase i, target126 S a x j) * (a i)^m := by
  rw [←prod_erase_mul _ _ (mem_univ i)]
  refine congrArg₂ (· * ·) (prod_congr rfl fun j hj => ?_) ?_
  · simp only [target126,Function.update_of_ne (mem_erase.mp hj).1]
  simp [target126,hi]

theorem target_insert126 (S : Finset I) {i : I} (_hi : i ∉ S) (a : I → ℝ) (x : I → ℕ) :
    (∏ j, target126 (insert i S) a x j) =
      (∏ j ∈ univ.erase i, target126 S a x j) * pois125 (a i) (x i) := by
  rw [←prod_erase_mul _ _ (mem_univ i)]
  refine congrArg₂ (· * ·) (prod_congr rfl fun j hj => ?_) ?_
  · simp [target126,(mem_erase.mp hj).1]
  simp [target126]

theorem pin_full126 (x y : I → ℕ) :
    (∏ j, pin126 univ x y j) = (if y=x then (1:ℝ) else 0) := by
  by_cases h : y = x
  · simp [h,pin126]
  rw [ite_eq_right h]
  obtain ⟨j,hj⟩ := not_forall.mp (mt funext h)
  exact prod_eq_zero (mem_univ j) (by simp [pin126,hj])

end PaperB.Overlap107
#print axioms PaperB.Overlap107.pin_nn126
#print axioms PaperB.Overlap107.pin_update126
#print axioms PaperB.Overlap107.pin_insert126
#print axioms PaperB.Overlap107.target_update126
#print axioms PaperB.Overlap107.target_insert126
#print axioms PaperB.Overlap107.pin_full126
