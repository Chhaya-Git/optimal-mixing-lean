module
public import Trace116

@[expose] public section

/-! The second-moment cycle series is bounded by a geometric series.
The j = 0 term is zero under the real division convention in Lean. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Filter
set_option maxHeartbeats 1500000

def cycleMean116 (d j : ℕ) := ((d:ℝ)-1)^j/(2*j:ℝ)

theorem cycleMean_nn116 {d : ℕ} (hd : 1 ≤ d) (n : ℕ) : 0 ≤ cycleMean116 d n := by
  have h : (1:ℝ) ≤ d := by exact_mod_cast hd
  exact div_nonneg (pow_nonneg (sub_nonneg.mpr h) _) (by positivity)

theorem cycle_term116 {d q : ℕ} {b C θ : ℝ} (hd : 1 ≤ d)
    (hc : ∀ n : ℕ, 1 ≤ n → |delta116 q θ n| ≤ C*b^n) (n : ℕ) :
    cycleMean116 d n * delta116 q θ n ^2 ≤ C^2 * ((d:ℝ)*b^2)^n := by
  by_cases hn : n = 0
  · simp [hn,cycleMean116]
    exact sq_nonneg _
  have hu : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hm : cycleMean116 d n ≤ (d:ℝ)^n :=
    (div_le_self (pow_nonneg (sub_nonneg.mpr hd') _) (by linarith only [hu] :
      (1:ℝ) ≤ 2*n)).trans (pow_le_pow_left₀ (sub_nonneg.mpr hd') (by linarith) _)
  have hs := pow_le_pow_left₀ (abs_nonneg _) (hc n (by omega)) 2
  rw [sq_abs] at hs
  refine (mul_le_mul hm hs (sq_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_pow,mul_pow,←pow_mul,←pow_mul,mul_comm n 2]
  ring

theorem summable116 {d q : ℕ} {b C θ : ℝ} (hd : 1 ≤ d) (hb : 0 < b)
    (ht : (d:ℝ)*b^2 < 1)
    (hc : ∀ n : ℕ, 1 ≤ n → |delta116 q θ n| ≤ C*b^n) :
    Summable (fun n : ℕ => cycleMean116 d n * delta116 q θ n ^2) := by
  have ht' := summable_geometric_of_lt_one
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hb.le _)) ht
  exact Summable.of_nonneg_of_le
    (fun n => mul_nonneg (cycleMean_nn116 hd n) (sq_nonneg _))
    (cycle_term116 hd hc) (ht'.mul_left (C^2))

theorem delta_small116 {d q : ℕ} {b C θ : ℝ} (hd : 1 ≤ d) (hb : 0 < b)
    (ht : (d:ℝ)*b^2 < 1)
    (hc : ∀ n : ℕ, 1 ≤ n → |delta116 q θ n| ≤ C*b^n) :
    ∀ᶠ n : ℕ in atTop, |delta116 q θ n| ≤ 1/2 := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hs : b^2 < 1 := (le_mul_of_one_le_left (sq_nonneg b) hd').trans_lt ht
  have hb' : b < 1 := by nlinarith
  have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one hb.le hb').const_mul C
  rw [mul_zero] at hh
  filter_upwards [eventually_ge_atTop 1,
    hh.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with n hn h
  exact (hc n hn).trans (le_of_lt h)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.cycleMean_nn116
#print axioms PaperB.Overlap107.cycle_term116
#print axioms PaperB.Overlap107.summable116
#print axioms PaperB.Overlap107.delta_small116
