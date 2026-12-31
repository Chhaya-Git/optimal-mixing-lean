module
public import Inverse135
public import Entry135
public import Pair135

@[expose] public section

/-! The two-colouring interaction has absolutely summable matrix powers at full strength. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Matrix Filter
open scoped Kronecker
variable {d q : ℕ} {ℓ r : ℝ}

theorem Scale.interaction_decay135 (H : Scale d q ℓ r) : decays135 (interaction135 d q) := by
  obtain ⟨b,C,hb,he,hi⟩ := H.kernel_decay135
  have hd : 1 ≤ (d:ℝ) := by linarith only [H.many,H.dp]
  have hh (n : ℕ) (hn : 1 ≤ n) (i j : oriented134 (@oneN117 q) × oriented134 (@oneN117 q)) :
      |((interaction135 d q)^n) i j| ≤ C^2*((1:ℝ)/4)^n := by
    have h₁ := hi n hn i.1 j.1
    have h₂ := hi n hn i.2 j.2
    have h₃ := mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)
    rw [interaction_pow135,Matrix.smul_apply,Matrix.kroneckerMap_apply,smul_eq_mul,abs_mul,
      abs_mul,abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hd) _)]
    refine (mul_le_mul (pow_le_pow_left₀ (sub_nonneg.mpr hd) (sub_le_self _ zero_le_one) n)
      h₃ (by positivity) (by positivity)).trans_eq ?_
    rw [←he,mul_pow,pow_right_comm b 2 n]
    ring
  intro i j
  apply (summable_nat_add_iff 1).mp
  have h := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num : (1:ℝ)/4 < 1)).mul_left (C^2)
  exact Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => hh (n+1) (by omega) i j)
    ((summable_nat_add_iff 1).mpr h)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.interaction_decay135
