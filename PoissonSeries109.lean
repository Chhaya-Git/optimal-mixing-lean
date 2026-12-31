module
public import EqualRows108
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Topology.Algebra.InfiniteSum.Order

@[expose] public section

/-! Poisson mixing of a bounded nondecreasing sequence and its comparison
with the value at a deterministic time. The parameter is real-valued. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real
set_option maxHeartbeats 1600000

def poissonWt (m : ℝ) (k : ℕ) := exp (-m)*(m^k/(k.factorial:ℝ))

theorem poisson_power (m z : ℝ) :
    HasSum (fun k => poissonWt m k * z^k) (exp (m*(z-1))) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (m*z)).mul_left (exp (-m))
  rw [← Real.exp_eq_exp_ℝ,← exp_add,show -m+m*z = m*(z-1) by ring] at h
  exact h.congr_fun (fun k => by unfold poissonWt; rw [mul_pow]; ring)

theorem poisson_one (m : ℝ) : HasSum (poissonWt m) 1 := by
  simpa using poisson_power m 1

/-- Apply the exponential moment bound only to the part above d.
The constant below d is bounded using monotonicity. -/
theorem poisson_compare {m u L : ℝ} (hm : 0 ≤ m) (hu : 0 ≤ u) (d : ℕ)
    {f : ℕ → ℝ} (hf : Monotone f) (h₀ : 0 ≤ f d) (h₁ : ∀ k, f k ≤ 1)
    (h : HasSum (fun k => poissonWt m k * f k) L) :
    L - exp (m*(exp u-1)-u*d) ≤ f d := by
  have hs := ((poisson_one m).mul_right (f d)).add
    ((poisson_power m (exp u)).mul_right (exp (-(u*d))))
  rw [one_mul,←exp_add,← sub_eq_add_neg] at hs
  rw [sub_le_iff_le_add]
  refine hasSum_le (fun k => ?_) h hs
  rw [mul_assoc,←mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by unfold poissonWt; positivity)
  rcases le_total k d with hk|hk
  · exact (hf hk).trans (le_add_of_nonneg_right (by positivity))
  rw [← Real.exp_nat_mul,← Real.exp_add]
  refine (h₁ k).trans (le_add_of_nonneg_of_le h₀ (Real.one_le_exp_iff.mpr ?_))
  linarith only [mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hk) hu]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.poisson_power
#print axioms PaperB.Overlap107.poisson_one
#print axioms PaperB.Overlap107.poisson_compare
