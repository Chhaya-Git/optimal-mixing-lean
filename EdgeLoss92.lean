module
public import Parameters91

@[expose] public section

namespace PaperB.Tables92
open Real

private theorem edge_room {d n : ℝ} (hd : 2 ≤ d) (hn : d^3 ≤ n) :
    d^2 + d ≤ n := by
  have hd₀ : 0 ≤ d := by linarith
  linarith only [hn, hd₀, mul_le_mul_of_nonneg_right hd hd₀,
    mul_le_mul_of_nonneg_right hd (sq_nonneg d)]

theorem edge_prob {d n : ℝ} (hd : 2 ≤ d) (hn : d^3 ≤ n) :
    0 ≤ d/n ∧ d/n ≤ 1 := by
  have hd₀ : 0 < d := by linarith
  have hn₀ : 0 < n := lt_of_lt_of_le (by positivity) hn
  exact ⟨by positivity, (div_le_one hn₀).mpr (by linarith only [edge_room hd hn, sq_nonneg d])⟩

/-- In the independent-edge graph the error of replacing an absence
probability by an exponential is at most one in the exponent. -/
theorem edge_loss {d n x : ℝ} (hd : 2 ≤ d) (hn : d^3 ≤ n)
    (hx : 0 ≤ x) (hx' : x ≤ n) (k : ℕ) (hk : (k:ℝ) = x) :
    exp (-(d/n)*x-1) ≤ (1-d/n)^k := by
  subst x
  have hd₀ : 0 < d := by linarith
  have hn₀ : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hp : 0 < 1-d/n := sub_pos.mpr ((div_lt_one hn₀).mpr
    (by linarith only [edge_room hd hn, pow_pos hd₀ 2]))
  have hlog := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv, inv_eq_one_div] at hlog
  have hlo : -log (1-d/n) * (1-d/n) ≤ d/n := by
    have hmul := (le_div_iff₀ hp).mp
      (show -log (1-d/n) + 1 ≤ 1/(1-d/n) by linarith only [hlog])
    linarith only [hmul]
  have herr : (k:ℝ)*(d/n)^2 ≤ 1-d/n := calc
    _ ≤ n*(d/n)^2 := mul_le_mul_of_nonneg_right hx' (sq_nonneg _)
    _ = d^2/n := by field_simp
    _ ≤ 1-d/n := by
      rw [le_sub_iff_add_le, ← add_div, div_le_one hn₀]
      exact edge_room hd hn
  rw [← Real.log_le_log_iff (exp_pos _) (pow_pos hp _), Real.log_exp, Real.log_pow]
  apply le_of_mul_le_mul_right _ hp
  linarith only [mul_le_mul_of_nonneg_left hlo hx, herr]

theorem edge_loss_nat {d n : ℝ} (hd : 2 ≤ d) (hn : d^3 ≤ n)
    (k : ℕ) (hk : (k:ℝ) ≤ n) :
    exp (-(d/n)*(k:ℝ)-1) ≤ (1-d/n)^k :=
  edge_loss hd hn (Nat.cast_nonneg k) hk k rfl

end PaperB.Tables92
#print axioms PaperB.Tables92.edge_prob
#print axioms PaperB.Tables92.edge_loss_nat
#print axioms PaperB.Tables92.edge_loss
