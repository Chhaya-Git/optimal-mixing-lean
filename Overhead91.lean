module
public import Setup91

@[expose] public section

noncomputable section
namespace PaperB.Penalty87
open Real

variable {V α : Type*} [Fintype V] [Fintype α] {d M Q : ℕ}

/-- The two marker bits give at most eight times d source types.
The histogram price has the same logarithm as the word price. -/
theorem overhead_bound (hd : 1 ≤ d) (hp : Fintype.card α ≤ 2*d)
    (he : Fintype.card V*d = 2*M) :
    overhead V α d M ≤
      104*(d : ℝ)^2*(1 + log (2*(Fintype.card V : ℝ)*d + 1)) := by
  let A : ℝ := Fintype.card (α × Bool × Bool)
  let L : ℝ := 1 + log (2*(Fintype.card V : ℝ)*d + 1)
  have hA : A ≤ 8*(d : ℝ) := by
    have h : (Fintype.card α : ℝ) ≤ 2*(d : ℝ) := by exact_mod_cast hp
    unfold A
    simp only [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [h]
  have hA₀ : 0 ≤ A := Nat.cast_nonneg _
  have hL : 1 ≤ L := by
    unfold L
    exact le_add_of_nonneg_right (Real.log_nonneg (by
      exact le_add_of_nonneg_left (by positivity)))
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hA₂ : A^2 ≤ (8*(d : ℝ))^2 := pow_le_pow_left₀ hA₀ hA 2
  have hcoef : 4*(d : ℝ)^2 + A + A^2 ≤ 104*(d : ℝ)^2 := by
    nlinarith only [hA, hA₂, hd', sq_nonneg ((d : ℝ) - 1)]
  have hcost : SlotsBF50.budget (α × Bool × Bool) M = A * L := by
    unfold SlotsBF50.budget ModeBE50.price A L
    rw [← he, Nat.cast_mul, ← mul_assoc]
  rw [overhead, hcost]
  calc
    _ ≤ (4*(d : ℝ)^2 + A + A^2)*L := by
      change 4*(d : ℝ)^2 + A * L + A^2 * L ≤ _
      rw [add_mul, add_mul]
      exact add_le_add (add_le_add (le_mul_of_one_le_right (by positivity) hL) le_rfl) le_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef hL₀

/-- A size condition paying for all histogram and simplicity overheads. -/
theorem overhead_small (hd : 1 ≤ d) (hp : Fintype.card α ≤ 2*d)
    (he : Fintype.card V*d = 2*M)
    (hs : 1040*(d : ℝ)^2*(1 + log (2*(Fintype.card V : ℝ)*d + 1)) *
      ((Q : ℝ)+1) ≤ Fintype.card V) :
    overhead V α d M ≤ (Fintype.card V : ℝ)/(10*((Q : ℝ)+1)) := by
  apply (overhead_bound hd hp he).trans
  rw [le_div_iff₀ (by positivity)]
  linarith only [hs]

end PaperB.Penalty87

#print axioms PaperB.Penalty87.overhead_bound
#print axioms PaperB.Penalty87.overhead_small
