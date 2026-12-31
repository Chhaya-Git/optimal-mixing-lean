module
public import Sign57

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Next57
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}


open Local56 Independent44 Lift52
open Star53 (act)
variable {C : Type*} {G N : Network V} {S : V → Finset C}
    {i : C} {t : LState G S} {x y : V} {b z : ℝ} {s r : Space i t}
    {F : Space i t → V → ℝ}
lemma projection (N : Network V) (hb : 0 < b) (F : Space i t → V → ℝ) :
    let a := Star53.act b t
    let μ := mass b i t
    mean μ ((data F b).rem a N) ≤ mean μ (I (data F b) a N) := by
  intro a μ
  unfold Fields.rem I loss
  rw [Star53.exchange,Star53.exchange]
  refine cmp fun x y _ => ?_
  rw [scalar]
  have v := shrink (pos hb) (star x) (err F b x (ball G x ∪ ball G y))
  refine (mul_le_mul_of_nonneg_left v (rate_pos hb _ _).le).trans ?_
  rw [← scalar]
  refine mono (fun j => (pos hb j).le) fun j =>
    mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have z : 0 ≤ (if (data F b).A j y then k N a ((data F b).A j) y else 0) :=
    ite_nonneg (k_nn N (fun v => rate_pos hb v t) _ _) le_rfl
  exact le_mul_of_one_le_right (rate_pos hb x t).le (le_add_of_nonneg_right z)

end Next57
