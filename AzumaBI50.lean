module
public import ShiftBI50

@[expose] public section

/-! Exponential concentration for a function of a uniform random bijection. -/
noncomputable section
open scoped Classical
open Finset Real
namespace AzumaBI50
set_option maxHeartbeats 1800000
variable {X Y : Type*} [Fintype X] [Fintype Y]
    {S : Finset (X ≃ Y)} {A : Finset X} {e : X ≃ Y} {x : X} {y z : Y}
    {F : (X ≃ Y) → ℝ} {a b c r u v : ℝ}

open CellBI50 MeanBI50
variable {n : ℕ}

def moment (F : (X ≃ Y) → ℝ) (r : ℝ) (S : Finset (X ≃ Y)) (n : ℕ) :=
  ∑ e ∈ S, exp (r*(F e-mean S F)) ≤ S.card*exp ((n:ℝ)*(8*r^2))

lemma start (F : (X ≃ Y) → ℝ) (r : ℝ) (g : X → Y) :
    moment F r (cell ∅ g) 0 := by
  rcases (cell ∅ g).eq_empty_or_nonempty with h|⟨e,h⟩
  · simp [moment,h]
  have he : cell ∅ g = {e} := by
    refine eq_singleton_iff_unique_mem.mpr ⟨h,?_⟩
    exact fun b hb => Equiv.ext fun i =>
      (mem.mp hb i (notMem_empty _)).trans (mem.mp h i (notMem_empty _)).symm
  simp [moment,he,mean]

variable (hf : changes F) (hr : 0 ≤ r) (hu : r ≤ 1/4)
include hf hr hu

lemma step (A : Finset X) (g : X → Y) (hx : x ∈ A)
    (h : ∀ y, moment F r (part (cell A g) x y) n) :
    moment F r (cell A g) (n+1) := by
  let S := cell A g
  have he (y : Y) :
      ∑ e ∈ part S x y, exp (r*(F e-mean S F)) ≤
        (part S x y).card * exp (r*(mean (part S x y) F-mean S F)) * exp ((n:ℝ)*(8*r^2)) := by
    let b := mean (part S x y) F
    have he (e : X ≃ Y) : exp (r*(F e-mean S F)) =
        exp (r*(F e-b)) * exp (r*(b-mean S F)) := by
      rw [← exp_add];congr 1;ring
    rw [sum_congr rfl (fun e _ => he e),← sum_mul,mul_right_comm]
    exact mul_le_mul_of_nonneg_right (h y) (exp_pos _).le
  unfold moment
  rw [← partition _ x]
  refine (sum_le_sum fun y _ => he y).trans ?_
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right (ShiftBI50.shift hf hr hu g hx)
    (exp_pos ((n:ℝ)*(8*r^2))).le).trans_eq ?_
  rw [mul_assoc,← exp_add,Nat.cast_succ]
  congr 2
  ring

lemma expose (A : Finset X) (g : X → Y) : moment F r (cell A g) A.card := by
  induction A using Finset.induction_on generalizing g with
  | empty => exact start _ _ _
  | @insert x A hx ih =>
    rw [card_insert_of_notMem hx]
    refine step hf hr hu _ _ (mem_insert_self x A) (fun y => ?_)
    rw [child (mem_insert_self x A),erase_insert hx]
    exact ih _

theorem azuma (a : X ≃ Y) :
    moment F r univ (Fintype.card X) := by
  have h : cell univ a = univ := by ext; simp [CellBI50.mem]
  rw [← h,← card_univ]
  exact expose hf hr hu _ _

end AzumaBI50
#print axioms AzumaBI50.azuma
