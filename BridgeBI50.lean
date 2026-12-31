module
public import AzumaBI50

@[expose] public section

/-! From one lower probability estimate to a tail bound, eliminating the unknown mean. -/
noncomputable section
open scoped Classical
open Finset Real
namespace BridgeBI50
set_option maxHeartbeats 1800000
variable {X Y : Type*} [Fintype X] [Fintype Y]
    {S : Finset (X ≃ Y)} {A : Finset X} {e : X ≃ Y} {x : X} {y z : Y}
    {F : (X ≃ Y) → ℝ} {a b c r u v : ℝ}

open CellBI50 MeanBI50

variable (hf : changes F) (hr : 0 ≤ r) (hu : r ≤ 1/4) (w : X ≃ Y)
include hf hr hu w

theorem tail (P : (X ≃ Y) → Prop) (h : ∀ e, P e → u ≤ F e) :
    ((univ.filter P).card:ℝ)/Fintype.card (X ≃ Y) ≤
      exp (Fintype.card X*(8*r^2) - r*(u-mean univ F)) := by
  have ht (e : X ≃ Y) (he : e ∈ univ.filter P) :
      exp (r*(u-mean univ F)) ≤ exp (r*(F e-mean univ F)) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (h _ (mem_filter.mp he).2) _) hr)
  have hv := ((sum_le_sum ht).trans (sum_le_sum_of_subset_of_nonneg
    (subset_univ _) (fun _ _ _ => (exp_pos _).le))).trans (AzumaBI50.azuma hf hr hu w)
  rw [sum_const,nsmul_eq_mul,card_univ] at hv
  have hp : 0 < (Fintype.card (X ≃ Y):ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨w⟩)
  rw [exp_sub,div_le_div_iff₀ hp (exp_pos _),mul_comm (exp _)]
  exact hv

theorem bridge (P Q : (X ≃ Y) → Prop)
    (hp : ∀ e, P e → F e ≤ u) (hq : ∀ e, Q e → v ≤ F e)
    (hl : exp (-b) ≤ ((univ.filter P).card:ℝ)/Fintype.card (X ≃ Y)) :
    ((univ.filter Q).card:ℝ)/Fintype.card (X ≃ Y) ≤
      exp (b+16*Fintype.card X*r^2+r*(u-v)) := by
  have he := hl.trans (tail (ShiftBI50.reverse hf) hr hu w P (u:=-u)
    (fun e h => neg_le_neg (hp e h)))
  rw [ShiftBI50.minus,exp_le_exp] at he
  refine (tail hf hr hu w Q hq).trans (exp_le_exp.mpr ?_)
  linarith only [he]

end BridgeBI50
#print axioms BridgeBI50.bridge
