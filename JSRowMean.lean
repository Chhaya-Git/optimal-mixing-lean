module
public import JSRows

@[expose] public section

/-! Pay for conditioning only the row under study. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107.Peel
open Finset SlotsBF50 Real Filter
set_option maxHeartbeats 1450000

variable {q n m d : ℕ} {f : Fin n → Fin q} {w : Slots m → Fin q}
    {C : Stub (Fin n) d → Label (Fin q)} {i : Fin q}

theorem fair_sum {D X : Type} [DecidableEq X] {A : Finset D} {P : Finset X}
    {g : D → X} (h : Fair A P g) (F : X → ℝ) {u : ℝ}
    (hu : ∑ x ∈ P, F x ≤ (P.card:ℝ)*u) :
    ∑ a ∈ A, F (g a) ≤ (A.card:ℝ)*u := by
  rcases A.eq_empty_or_nonempty with he|he
  · simp [he]
  obtain ⟨a,ha⟩ := he
  have hp : 0 < (P.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_,h.1 a ha⟩)
  apply le_of_mul_le_mul_left _ hp
  have hm : Set.MapsTo g ↑A ↑P := fun a ha => h.1 a ha
  rw [←sum_fiberwise_of_maps_to hm, mul_sum]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg A.card)).trans_eq
    (by ring))
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  have he : ∑ a ∈ A.filter (fun a => g a = x), F (g a) =
      ∑ _a ∈ A.filter (fun a => g a = x), F x :=
    sum_congr rfl fun _ ha => congrArg F (mem_filter.mp ha).2
  rw [he,sum_const,nsmul_eq_mul,←mul_assoc,←Nat.cast_mul,h.size hx]

theorem row_cost (n d : ℕ) (f : Fin n → Fin q) (i : Fin q) :
    exp (ModeBE50.price (Fin q) (Fintype.card (Stub (Row f i) d))) ≤
      loss115 0 q (2*d) n * exp q := by
  have hc : Fintype.card (Row f i) ≤ n :=
    (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n)
  have hw : 2*(Fintype.card (Stub (Row f i) d):ℝ) + 1 ≤ n*((2:ℝ)*d) + 1 := by
    rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hc)
      (Nat.cast_nonneg (α:=ℝ) d)]
  unfold ModeBE50.price loss115
  rw [Fintype.card_fin]
  push_cast
  rw [pow_zero,one_mul,mul_add,mul_one,exp_add,exp_nat_mul,
    exp_log (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hw q) (exp_pos _).le

end PaperB.Overlap107.Peel
#print axioms PaperB.Overlap107.Peel.fair_sum
#print axioms PaperB.Overlap107.Peel.row_cost
