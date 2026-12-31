module
public import Event96

@[expose] public section

noncomputable section
namespace PaperB.Redraw93
open Real

private theorem pow_swap (j k : ℕ) : ((2:ℝ)^j)^k = ((2:ℝ)^k)^j := by
  rw [← pow_mul, ← pow_mul, Nat.mul_comm]

/-- Stop immediately after the fiftieth power first exceeds ℓ¹³.
The final level still has square at most ℓ. -/
theorem dyadic_depth {ℓ : ℝ} (hl : (2:ℝ)^50 ≤ ℓ) :
    ∃ N : ℕ, ℓ^13 ≤ ((2:ℝ)^N)^50 ∧ ((2:ℝ)^N)^2 ≤ ℓ := by
  have hl' : 1 ≤ ℓ := by linarith
  obtain ⟨j,hj,hk⟩ := exists_nat_pow_near (one_le_pow₀ hl' : 1 ≤ ℓ^13)
    (by norm_num : (1:ℝ) < (2:ℝ)^50)
  refine ⟨j+1, ?_, ?_⟩
  · rw [pow_swap]
    exact hk.le
  · apply le_of_pow_le_pow_left₀ (by decide : (25:ℕ) ≠ 0) (by linarith)
    rw [← pow_mul, show 2*25 = (50:ℕ) by decide, pow_swap, pow_succ']
    calc
      _ ≤ ℓ * ℓ^13 := mul_le_mul hl hj (by positivity) (by linarith)
      _ = ℓ^14 := (pow_succ' _ _).symm
      _ ≤ _ := pow_le_pow_right₀ hl' (by decide)

/-- The last fraction is rounded up to the floor requested by the
reciprocal estimate. All earlier terms satisfy the same lower bound. -/
def dyadic_fraction (ℓ : ℝ) (j : ℕ) := max (1/((2:ℝ)^j)^50) (1/ℓ^13)

theorem dyadic_min {ℓ : ℝ} (hl : 1 ≤ ℓ) (j : ℕ) :
    1/(2*ℓ^13) ≤ dyadic_fraction ℓ j := by
  have hp := zero_lt_one.trans_le hl
  apply le_trans _ (le_max_right _ _)
  exact one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_left
    (by positivity) (by norm_num))

theorem dyadic_end {ℓ : ℝ} {N : ℕ} (hl : 1 ≤ ℓ) (he : ℓ^13 ≤ ((2:ℝ)^N)^50) :
    dyadic_fraction ℓ N ≤ 1/ℓ^13 := by
  have hp := zero_lt_one.trans_le hl
  exact max_le (one_div_le_one_div_of_le (by positivity) he) le_rfl

theorem dyadic_decay {ℓ : ℝ} {N j : ℕ} (hl : 1 ≤ ℓ)
    (he : ((2:ℝ)^N)^2 ≤ ℓ) (hj : j ≤ N) :
    dyadic_fraction ℓ j ≤ 1/(4:ℝ)^j := by
  have h4 : (4:ℝ)^j = ((2:ℝ)^j)^2 := by rw [pow_swap]; norm_num
  rw [h4]
  have hj' : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  apply max_le
  · exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hj' (by decide))
  · apply one_div_le_one_div_of_le (by positivity)
    have hh : (2:ℝ)^j ≤ (2:ℝ)^N := pow_le_pow_right₀ (by norm_num) hj
    exact ((pow_le_pow_left₀ (by positivity) hh 2).trans he).trans
      (le_self_pow₀ hl (by decide : 13 ≠ 0))

theorem dyadic_count (N : ℕ) : (N:ℝ)+1 ≤ 2^N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, pow_succ]
    linarith only [ih, Nat.cast_nonneg (α:=ℝ) n]

end PaperB.Redraw93

#print axioms PaperB.Redraw93.dyadic_depth
#print axioms PaperB.Redraw93.dyadic_min
#print axioms PaperB.Redraw93.dyadic_end
#print axioms PaperB.Redraw93.dyadic_decay
#print axioms PaperB.Redraw93.dyadic_count
