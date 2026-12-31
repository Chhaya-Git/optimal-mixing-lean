module
public import Near131
public import Product131

@[expose] public section

/-! Evaluation of the disjoint-system target, including the power of d that cancels the normalization by port counts. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter
variable {K : Type} [Fintype K] {d q : ℕ}

theorem value_eq131 {k : ℕ} (hq : 3 ≤ q) (hd : q-1 ≤ d) (r : Fin k → ℕ) :
    value131 (turn129 (lengths129 r)) d q =
      ((d:ℝ)-1)^(Fintype.card (pos129 (lengths129 r))) * trace_product131 d q r := by
  have hd' : 0 < d := by omega
  have hq' : 1 < (q:ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hm : 0 < mOne117 q := mul_pos (Nat.cast_pos.mpr (show 0 < q by omega)) (sub_pos.mpr hq')
  have hc : (d:ℝ) / mOne117 q ≠ 0 := by positivity
  rw [value131,product131 hq hd,show (d:ℝ)*(d-1)/mOne117 q =
    (d:ℝ)/mOne117 q * (d-1) by ring,mul_pow,mul_assoc,mul_comm,
    mul_div_cancel_right₀ _ (pow_ne_zero _ hc)]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.value_eq131
