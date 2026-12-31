module
public import Damping119
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section

/-! Compare the principal angle with its chord. Away from the peaks,
geometric decay dominates the scaling by any fixed power of √n. -/
noncomputable section
open scoped Topology
namespace PaperB.Overlap107
open Real Filter
set_option maxHeartbeats 1200000

theorem chord119 {x : ℝ} (hx : |x| ≤ Real.pi) :
    |x| ≤ 2 * ‖Complex.exp (x * Complex.I) - 1‖ := by
  refine (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp ?_
  rw [sq_abs,mul_pow,Complex.sq_norm,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
    Complex.norm_exp_ofReal_mul_I,Complex.normSq_one,map_one,mul_one,
    Complex.exp_ofReal_mul_I_re]
  linarith only [cos_damping119 hx,sq_nonneg x]

theorem away_decay119 (b : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (hr : ρ < 1) :
    Tendsto (fun n : ℕ => Real.sqrt n ^ b * ρ^n) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => by positivity) (fun n => ?_)
    (tendsto_pow_const_mul_const_pow_of_lt_one b hρ hr)
  have hn : Real.sqrt n ≤ (n:ℝ) := by
    apply Real.sqrt_le_self_iff.mpr
    rcases Nat.eq_zero_or_pos n with h|h
    · exact Or.inl (by simp [h])
    exact Or.inr (by exact_mod_cast (show 1 ≤ n from h))
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Real.sqrt_nonneg n) hn b) (pow_nonneg hρ n)

theorem away_power119 (b : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (hr : ρ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, Real.sqrt n ^ b * ρ^n ≤ C := by
  obtain ⟨C,hC⟩ := (away_decay119 b hρ hr).bddAbove_range
  exact ⟨max C 1,lt_max_of_lt_right zero_lt_one,
    fun n => (hC (Set.mem_range_self n)).trans (le_max_left _ _)⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.chord119
#print axioms PaperB.Overlap107.away_decay119
#print axioms PaperB.Overlap107.away_power119
