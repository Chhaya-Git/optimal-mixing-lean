module
public import CycleSum116

@[expose] public section

/-! Deterministic series for the logarithm of the cycle product. The
first controls the mean correction and the second the sum of variances.
These estimates make no assertion about the underlying random variables. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Filter
set_option maxHeartbeats 1500000

theorem cycle_log_bounds116 {x : ℝ} (h : |x| ≤ 1/2) :
    |log (1+x)-x| ≤ 2*x^2 ∧ log (1+x)^2 ≤ 4*x^2 := by
  have hx : 1/2 ≤ 1+x := by linarith only [(abs_le.mp h).1]
  have hp : 0 < 1+x := by linarith only [hx]
  have he : |log (1+x)-x| ≤ 2*x^2 := by
    have ht : log (1+x)-x ≤ 0 := by linarith only [log_le_sub_one_of_pos hp]
    rw [abs_of_nonpos ht]
    have h₁ : 1-(1+x)⁻¹ = x - x^2/(1+x) := by field_simp; ring
    have h₂ := one_sub_inv_le_log_of_pos hp
    rw [h₁] at h₂
    have h₃ : x^2/(1+x) ≤ 2*x^2 := by
      rw [div_le_iff₀ hp]
      linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg x)]
    linarith only [h₂,h₃]
  have hh : |log (1+x)| ≤ 2*|x| := by
    have h₁ := abs_add_le (log (1+x)-x) x
    rw [sub_add_cancel] at h₁
    have h₂ := mul_le_mul_of_nonneg_left h (abs_nonneg x)
    rw [←sq,sq_abs] at h₂
    linarith only [h₁,h₂,he]
  have hu := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs,mul_pow,sq_abs] at hu
  exact ⟨he,by norm_num at hu; exact hu⟩

theorem cycle_compare116 {d q : ℕ} {θ : ℝ} (hd : 1 ≤ d)
    (hs : Summable (fun n : ℕ => cycleMean116 d n * delta116 q θ n ^2))
    (he : ∀ᶠ n : ℕ in atTop, |delta116 q θ n| ≤ 1/2)
    {K : ℝ} {f : ℝ → ℝ} (hf : ∀ x, |x| ≤ 1/2 → |f x| ≤ K*x^2) :
    Summable (fun n : ℕ => cycleMean116 d (n+3) * f (delta116 q θ (n+3))) := by
  refine (summable_nat_add_iff (f:=fun n => cycleMean116 d n * f (delta116 q θ n)) 3).2 ?_
  refine Summable.of_norm_bounded_eventually (hs.mul_left K) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [he] with n hn
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (cycleMean_nn116 hd _),mul_left_comm K]
  exact mul_le_mul_of_nonneg_left (hf _ hn) (cycleMean_nn116 hd n)

theorem cycle_log_sum116 {d q : ℕ} {θ : ℝ} (hd : 1 ≤ d)
    (hs : Summable (fun n : ℕ => cycleMean116 d n * delta116 q θ n ^2))
    (he : ∀ᶠ n : ℕ in atTop, |delta116 q θ n| ≤ 1/2) :
    Summable (fun n : ℕ => cycleMean116 d (n+3) *
      (log (1+delta116 q θ (n+3))-delta116 q θ (n+3))) ∧
    Summable (fun n : ℕ => cycleMean116 d (n+3) * log (1+delta116 q θ (n+3))^2) := by
  constructor
  · exact cycle_compare116 hd hs he (K:=2) (f:=fun x => log (1+x)-x)
      (fun _ hx => (cycle_log_bounds116 hx).1)
  exact cycle_compare116 hd hs he (K:=4) (f:=fun x => log (1+x)^2)
    (fun _ hx => (abs_of_nonneg (sq_nonneg _)).trans_le (cycle_log_bounds116 hx).2)

theorem summable_log116 {d q : ℕ} {b C θ : ℝ} (hd : 1 ≤ d) (hb : 0 < b)
    (ht : (d:ℝ)*b^2 < 1)
    (hc : ∀ n : ℕ, 1 ≤ n → |delta116 q θ n| ≤ C*b^n) :
    Summable (fun n : ℕ => cycleMean116 d (n+3) *
      (log (1+delta116 q θ (n+3))-delta116 q θ (n+3))) ∧
    Summable (fun n : ℕ => cycleMean116 d (n+3) * log (1+delta116 q θ (n+3))^2) :=
  cycle_log_sum116 hd (summable116 hd hb ht hc) (delta_small116 hd hb ht hc)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.cycle_log_bounds116
#print axioms PaperB.Overlap107.cycle_log_sum116
#print axioms PaperB.Overlap107.summable_log116
